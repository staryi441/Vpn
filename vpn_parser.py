#!/usr/bin/env python3
"""
Сборка VPN-подписки (vpn.txt) из трёх списков источников.

Входные файлы (по одной ссылке в строке, всё после # игнорируется):
  vpn_repos.txt     — репозитории / raw-ссылки на txt со списками конфигов (скачиваются как есть)
  vpn_bots.txt      — ссылки-подписки из VPN Telegram-ботов (скачиваются как клиент Happ)
  vpn_channels.txt  — Telegram-каналы (@name, t.me/name, https://t.me/s/name): из постов берутся
                      готовые конфиги и ссылки на подписки
Дополнительно: секрет/переменная окружения SUBSCRIPTIONS — ссылки-подписки ботов (как vpn_bots.txt),
чтобы личные ссылки не лежали в публичном репозитории.

Что делает скрипт:
  1. Собирает конфиги всех протоколов: vless, vmess, trojan, ss, ssr, hysteria, hysteria2/hy2,
     tuic, wireguard, anytls. Тело подписки может быть plain или base64.
  2. Убирает дубли и приватные адреса, проверяет, что хост жив (TCP-connect) с серверов GitHub.
     Это ТОЛЬКО предварительный фильтр: окончательную проверку делает клиент.
  3. Ведёт историю (vpn_state.json): конфиги, которых уже нет в источниках, но которые ещё живы,
     остаются; мёртвые выбрасываются после MAX_FAILS подряд неудачных проверок.
  4. Страну и хостинг определяет по IP САМОГО КОНФИГА (старое имя из источника отбрасывается)
     и переименовывает: 🇳🇱 Нидерланды 1 HOSTKEY B.V.
  5. Пишет vpn.txt: заголовки подписки (название, описание, «Поддержка», «Сайт») + ссылки
     vless://, vmess://, trojan://, ss:// и т.д.

Только стандартная библиотека Python.
"""
import base64
import concurrent.futures as cf
import hashlib
import html
import ipaddress
import json
import os
import re
import socket
import ssl
import time
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlsplit, quote, parse_qs

ROOT = Path(__file__).resolve().parent
REPOS_FILE = ROOT / "vpn_repos.txt"
BOTS_FILE = ROOT / "vpn_bots.txt"
CHANNELS_FILE = ROOT / "vpn_channels.txt"
STATE_FILE = ROOT / "vpn_state.json"
OUT_TXT = ROOT / "vpn.txt"

# ─────────── что видит пользователь в VPN-клиенте (правь под себя) ───────────
PROFILE_TITLE = "StaryiVPN"                      # название провайдера
ANNOUNCE = "Бесплатная VPN подписка."           # текст под названием
SUPPORT_URL = ""                                 # кнопка «Поддержка», пусто = без кнопки
WEB_URL = "https://github.com/staryi441/Proxy"   # кнопка «Сайт», пусто = без кнопки
UPDATE_INTERVAL_H = 3                            # как часто клиент обновляет подписку
NUMBERING = True                                 # True: «Нидерланды 1 HOSTKEY», False: «Нидерланды HOSTKEY»
MAX_PUBLISH = 3000                               # максимум конфигов в vpn.txt (0 = без ограничения)
# ──────────────────────────────────────────────────────────────────────────────

PAGES_PER_CHANNEL = 3     # страниц истории на канал
FETCH_TIMEOUT = 25
MAX_BODY = 30_000_000     # байт на один файл/подписку
CONNECT_TIMEOUT = 3.5
ATTEMPTS = 2              # попыток TCP-подключения (останавливаемся на первой удачной)
WORKERS = 200
MAX_FAILS = 8             # проверок подряд (~сутки при запуске раз в 3 часа) до удаления
MAX_NEW_PER_RUN = 15000   # защита от заливки мусора
DEAD_TTL_H = 48           # часов не перепроверяем конфиг, который был мёртв (иначе мёртвые источники съедают лимит)
MAX_SOURCE_SIZE = 200     # файл/подписка из репозитория или найденная в канале, где БОЛЬШЕ стольки конфигов — пропускается целиком
                          # (мелкие списки обычно свежее и чище; на ссылки из vpn_bots.txt и на посты каналов не действует)
MAX_NEW_SUB_URLS = 80     # новых неизвестных ссылок из постов каналов за запуск
SUB_MAX_FAILS = 8         # сколько раз подряд найденная в канале подписка может не отдать конфигов
GH_MAX_FILES = 30         # файлов с одного репозитория/папки
PING_STEP_MS = 10

HAPP_VERSION = "2.7.0"
UA_BROWSER = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Safari/537.36"
UA_HAPP = f"Happ/{HAPP_VERSION}/android"

SCHEMES = ("vless", "vmess", "trojan", "ssr", "ss", "hysteria2", "hy2", "hysteria",
           "tuic", "wireguard", "wg", "anytls")
UDP_SCHEMES = ("hysteria2", "hy2", "hysteria", "tuic", "wireguard", "wg")
CFG_RE = re.compile(r"(?<![A-Za-z0-9])(?:%s)://[^\s\"'<>]+" % "|".join(SCHEMES))
URL_RE = re.compile(r"https?://[^\s\"'<>]+")
POST_RE = re.compile(r'data-post="[^"/]+/(\d+)"')
SKIP_HOSTS = (
    "t.me", "telegram.me", "telegram.org", "telegra.ph", "telesco.pe", "cdn-telegram.org",
    "youtube.com", "youtu.be", "instagram.com", "twitter.com", "x.com", "vk.com",
    "play.google.com", "apps.apple.com", "apple.com", "google.com", "wikipedia.org",
    "happ.su", "github.com",
)
GH_RE = re.compile(r"^https?://github\.com/([^/]+)/([^/#?]+?)(?:\.git)?(?:/(blob|raw|tree)/([^/]+)(?:/(.*?))?)?/?(?:[?#].*)?$")
GH_SKIP_NAMES = {"LICENSE", "README", "Dockerfile", "CODEOWNERS", "Makefile"}
GH_EXT_OK = {"", ".txt", ".list", ".sub", ".conf", ".text"}


def now_str():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")


def log(*a):
    print(*a, flush=True)


# ───────────────────────── загрузка источников ─────────────────────────

def fetch(url, ua=UA_BROWSER, extra=None):
    h = {"User-Agent": ua}
    h.update(extra or {})
    req = urllib.request.Request(url, headers=h)
    with urllib.request.urlopen(req, timeout=FETCH_TIMEOUT) as resp:
        return resp.read(MAX_BODY).decode("utf-8", errors="replace")


def fetch_as_happ(url):
    """Имитация клиента Happ. HWID постоянный для каждой ссылки — «устройства» не плодятся."""
    hwid = hashlib.sha1(url.encode()).hexdigest()[:16]
    return fetch(url, UA_HAPP, {
        "Accept": "*/*",
        "x-hwid": hwid,
        "x-device-os": "Android",
        "x-ver-os": "13",
        "x-device-model": "Pixel 7",
    })


def load_lines(path):
    out = []
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            line = line.split("#", 1)[0].strip()
            if line:
                out.append(line)
    return list(dict.fromkeys(out))


def load_bot_subs():
    urls = load_lines(BOTS_FILE)
    urls += [l.strip() for l in os.environ.get("SUBSCRIPTIONS", "").splitlines() if l.strip()]
    return [u for u in dict.fromkeys(urls) if u.startswith("http")]


def channel_name(ref):
    """@name | name | t.me/name | https://t.me/s/name | https://t.me/name/123 -> name (или None)."""
    ref = ref.strip()
    m = re.match(r"^(?:https?://)?(?:www\.)?(?:t\.me|telegram\.me)/(.+)$", ref)
    if m:
        path = m.group(1).split("?")[0].strip("/")
        parts = path.split("/")
        if parts[0] == "s" and len(parts) > 1:
            parts = parts[1:]
        name = parts[0]
        if name.startswith("+") or name == "joinchat":      # приватные приглашения прочитать нельзя
            return None
        return name
    ref = ref.lstrip("@")
    return ref if re.fullmatch(r"[A-Za-z0-9_]{4,}", ref) else None


def gh_api(path):
    headers = {"User-Agent": UA_BROWSER, "Accept": "application/vnd.github+json"}
    tok = os.environ.get("GITHUB_TOKEN")
    if tok:
        headers["Authorization"] = f"Bearer {tok}"
    req = urllib.request.Request(f"https://api.github.com{path}", headers=headers)
    with urllib.request.urlopen(req, timeout=FETCH_TIMEOUT) as r:
        return json.loads(r.read())


def expand_repo_url(url):
    """Ссылка на репозиторий/папку/файл -> список прямых (raw) ссылок на файлы."""
    m = GH_RE.match(url)
    if not m:
        return [url]                      # raw.githubusercontent.com, gist, любой сайт — как есть
    user, repo, kind, branch, path = m.groups()
    path = (path or "").strip("/")
    if kind in ("blob", "raw") and path:
        return [f"https://raw.githubusercontent.com/{user}/{repo}/{branch}/{path}"]
    api = f"/repos/{user}/{repo}/contents/{quote(path)}" + (f"?ref={branch}" if branch else "")
    try:
        items = gh_api(api)
    except Exception as e:
        log(f"  ! {user}/{repo}: {e}")
        return []
    out = []
    for it in items if isinstance(items, list) else []:
        name = it.get("name", "")
        ext = os.path.splitext(name)[1].lower()
        if (it.get("type") == "file" and it.get("download_url") and it.get("size", 0) <= MAX_BODY
                and ext in GH_EXT_OK and name not in GH_SKIP_NAMES and not name.startswith(".")):
            out.append(it["download_url"])
    return out[:GH_MAX_FILES]


def scrape_channel(channel):
    """Возвращает (сырые конфиги, ссылки http) из нескольких страниц истории канала."""
    cfgs, urls, before = [], [], None
    for _ in range(PAGES_PER_CHANNEL):
        url = f"https://t.me/s/{channel}" + (f"?before={before}" if before else "")
        try:
            page = html.unescape(fetch(url))
        except Exception as e:
            log(f"  ! {channel}: {e}")
            break
        cfgs += CFG_RE.findall(page)
        urls += URL_RE.findall(page)
        ids = [int(i) for i in POST_RE.findall(page)]
        if not ids or (before is not None and min(ids) >= before):
            break
        before = min(ids)
    return cfgs, urls


def clean_url(u):
    return html.unescape(u).rstrip(".,;:)'\"]")


def useful_url(u):
    host = (urlsplit(u).hostname or "").lower()
    return bool(host) and not any(host == h or host.endswith("." + h) for h in SKIP_HOSTS)


# ───────────────────────── разбор ─────────────────────────

def b64_loose(s):
    s = re.sub(r"\s+", "", s)
    s += "=" * (-len(s) % 4)
    try:
        return base64.b64decode(s)
    except Exception:
        try:
            return base64.urlsafe_b64decode(s)
        except Exception:
            return b""


def configs_from_body(body):
    found = CFG_RE.findall(body)
    if not found:  # тело целиком в base64
        found = CFG_RE.findall(b64_loose(body).decode("utf-8", "replace"))
    return found


def normalize(link):
    """Ссылка -> dict(scheme, host, port, key, ...) или None."""
    link = clean_url(link)
    scheme = link.split("://", 1)[0]
    if scheme not in SCHEMES:
        return None
    try:
        if scheme == "vmess":
            raw = link[len("vmess://"):].split("#")[0]
            j = json.loads(b64_loose(raw).decode("utf-8", "replace"))
            host, port = str(j["add"]).strip().lower(), int(j["port"])
            e = {"scheme": scheme, "host": host, "port": port,
                 "key": f"vmess|{host}|{port}|{j.get('id', '')}", "vmess": j}
            if str(j.get("tls", "")).lower() == "tls":
                e["tls_sni"] = j.get("sni") or j.get("host") or host
            return e

        if scheme == "ssr":
            dec = b64_loose(link[6:].split("#")[0]).decode("utf-8", "replace")
            main, _, qs = dec.partition("/?")
            host, port, proto, method, obfs, pw = main.rsplit(":", 5)
            host = host.strip("[]").lower()
            return {"scheme": scheme, "host": host, "port": int(port),
                    "key": f"ssr|{host}|{port}|{pw}", "ssr_main": main, "ssr_qs": qs}

        base = link.split("#", 1)[0]
        if scheme == "ss" and "@" not in base:      # старая форма ss://base64(method:pass@host:port)
            dec = b64_loose(base[5:]).decode("utf-8", "replace")
            userinfo, _, hostport = dec.rpartition("@")
            if not userinfo or not hostport:
                return None
            # приводим к стандарту SIP002: ss://base64url(method:pass)@host:port
            base = "ss://" + base64.urlsafe_b64encode(userinfo.encode()).decode().rstrip("=") + "@" + hostport
        u = urlsplit(base)
        host, port = (u.hostname or "").lower(), u.port
        if not host or not port:
            return None
        e = {"scheme": scheme, "host": host, "port": port,
             "key": f"{scheme}|{host}|{port}|{u.username or ''}|{u.password or ''}", "base": base}
        if scheme in ("vless", "trojan", "anytls"):
            q = {k: v[0] for k, v in parse_qs(u.query).items() if v}
            sec = q.get("security") or ("tls" if scheme in ("trojan", "anytls") else "none")
            if sec in ("tls", "reality"):
                e["tls_sni"] = q.get("sni") or q.get("peer") or q.get("host") or host
        return e
    except Exception:
        return None


def is_public_host(host):
    try:
        return ipaddress.ip_address(host).is_global
    except ValueError:
        return True          # доменное имя


def build_link(e, name):
    """Собирает ссылку того же протокола с новым именем."""
    name = re.sub(r"[#\r\n]", " ", name).strip()
    if e["scheme"] == "vmess":
        j = dict(e["vmess"])
        j["ps"] = name
        raw = json.dumps(j, ensure_ascii=False, separators=(",", ":"))
        return "vmess://" + base64.b64encode(raw.encode()).decode()
    if e["scheme"] == "ssr":
        params = [p for p in e["ssr_qs"].split("&") if p and not p.startswith("remarks=")]
        params.append("remarks=" + base64.urlsafe_b64encode(name.encode()).decode().rstrip("="))
        raw = e["ssr_main"] + "/?" + "&".join(params)
        return "ssr://" + base64.urlsafe_b64encode(raw.encode()).decode().rstrip("=")
    return f"{e['base']}#{name}"


# ───────────────────────── проверка ─────────────────────────

def check_host(host, port, scheme):
    """Возвращает (пинг_мс | None, ip). Для UDP-протоколов TCP-проверка невозможна — смотрим только DNS."""
    try:
        infos = socket.getaddrinfo(host, port, socket.AF_INET, socket.SOCK_STREAM)
    except OSError:
        return None, None
    if not infos:
        return None, None
    ip = infos[0][4][0]
    if not ipaddress.ip_address(ip).is_global:
        return None, None
    if scheme in UDP_SCHEMES:
        return 0.0, ip
    for _ in range(ATTEMPTS):
        t0 = time.perf_counter()
        try:
            with socket.create_connection((ip, port), timeout=CONNECT_TIMEOUT):
                pass
            return (time.perf_counter() - t0) * 1000, ip
        except OSError:
            pass
    return None, ip


def tls_probe(ip, port, sni):
    """Настоящее TLS-рукопожатие с SNI конфига (для tls/reality). Живой прокси его проходит,
    «зомби»-порт, который просто принимает TCP, — нет. Сертификат не проверяем."""
    ctx = ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    try:
        with socket.create_connection((ip, port), timeout=CONNECT_TIMEOUT) as sock:
            with ctx.wrap_socket(sock, server_hostname=sni):
                return True
    except (OSError, ssl.SSLError, ValueError):
        return False


def check_all(entries):
    results = {}
    with cf.ThreadPoolExecutor(max_workers=WORKERS) as pool:
        futs = {pool.submit(check_host, e["host"], e["port"], e["scheme"]): e["key"] for e in entries}
        for fut in cf.as_completed(futs):
            try:
                results[futs[fut]] = fut.result()
            except Exception:
                results[futs[fut]] = (None, None)
    return results


# ───────────────────────── страна / хостинг ─────────────────────────

def flag(cc):
    if not cc or len(cc) != 2 or not cc.isalpha():
        return "🌐"
    return "".join(chr(0x1F1E6 + ord(c) - 65) for c in cc.upper())


def clean_org(org):
    return re.sub(r"^AS\d+\s+", "", org or "").strip()[:30]


def geo_lookup(ips):
    """ip-api.com (batch, русский язык). Возвращает {ip: [cc, страна, хостинг]}."""
    out, ips = {}, sorted(set(ips))
    for i in range(0, len(ips), 100):
        body = json.dumps([
            {"query": ip, "fields": "status,query,country,countryCode,isp,org", "lang": "ru"}
            for ip in ips[i:i + 100]
        ]).encode()
        for attempt in range(3):
            try:
                req = urllib.request.Request(
                    "http://ip-api.com/batch", data=body, headers={"Content-Type": "application/json"})
                with urllib.request.urlopen(req, timeout=30) as r:
                    for row in json.loads(r.read()):
                        if row.get("status") == "success":
                            out[row["query"]] = [row["countryCode"], row["country"],
                                                 clean_org(row.get("org") or row.get("isp"))]
                break
            except Exception as e:
                log(f"  ! geo: {e}")
                time.sleep(5 * (attempt + 1))
        time.sleep(4.5)       # лимит ip-api: 15 batch-запросов в минуту
    return out


def geo_fallback(ips, limit=2000):
    """Запасной вариант (ipwho.is, по одному IP), если ip-api не ответил."""
    def one(ip):
        try:
            with urllib.request.urlopen(
                    f"https://ipwho.is/{ip}?lang=ru&fields=success,country,country_code,connection",
                    timeout=15) as r:
                d = json.loads(r.read())
            if d.get("success"):
                c = d.get("connection") or {}
                return ip, [d["country_code"], d["country"], clean_org(c.get("org") or c.get("isp"))]
        except Exception:
            pass
        return ip, None
    with cf.ThreadPoolExecutor(8) as pool:
        return {ip: g for ip, g in pool.map(one, ips[:limit]) if g}


# ───────────────────────── состояние ─────────────────────────

def load_state():
    if STATE_FILE.exists():
        try:
            st = json.loads(STATE_FILE.read_text(encoding="utf-8"))
            st.setdefault("configs", {})
            st.setdefault("subs", {})
            st.setdefault("ignored", [])
            st.setdefault("dead", {})
            return st
        except (OSError, ValueError):
            log("! vpn_state.json повреждён, начинаем с нуля")
    return {"configs": {}, "subs": {}, "ignored": [], "dead": {}}


def hkey(key):
    return hashlib.sha1(key.encode()).hexdigest()[:12]


def dump_state(st):
    """Компактно, одна запись на строку: git хранит только изменившиеся строки."""
    chunks = []
    for name in sorted(st):
        v = st[name]
        if isinstance(v, dict):
            rows = ",\n".join(
                json.dumps(k, ensure_ascii=False) + ":" +
                json.dumps(v[k], ensure_ascii=False, sort_keys=True, separators=(",", ":"))
                for k in sorted(v))
            chunks.append(f'"{name}":{{\n{rows}\n}}')
        else:
            chunks.append(f'"{name}":' + json.dumps(v, ensure_ascii=False))
    return "{\n" + ",\n".join(chunks) + "\n}\n"


def header_lines():
    h = [
        f"#profile-update-interval: {UPDATE_INTERVAL_H}",
        f"#profile-title: {PROFILE_TITLE}",
        "#subscription-userinfo: upload=0; download=0; total=0; expire=0",
    ]
    if SUPPORT_URL:
        h.append(f"#support-url: {SUPPORT_URL}")
    if WEB_URL:
        h.append(f"#profile-web-page-url: {WEB_URL}")
    if ANNOUNCE:
        h.append("#announce: base64:" + base64.b64encode(ANNOUNCE.encode()).decode())
    return h


def good_configs(raw):
    return [n for n in (normalize(l) for l in raw) if n and is_public_host(n["host"])]


def main():
    ts = now_str()
    st = load_state()
    cfgs, subs, ignored, dead = st["configs"], st["subs"], set(st["ignored"]), st["dead"]
    now_h = int(time.time() // 3600)
    dead = {h: t for h, t in dead.items() if now_h - t < DEAD_TTL_H}
    st["dead"] = dead
    candidates = {}

    def add(items):
        for n in items:
            candidates.setdefault(n["key"], n)

    # 1. репозитории / raw-списки — скачиваем как есть
    for src in load_lines(REPOS_FILE):
        files = expand_repo_url(src)
        total = 0
        for f in files:
            try:
                raw = configs_from_body(fetch(f))
            except Exception as e:
                log(f"  ! {f}: {e}")
                continue
            if len(raw) > MAX_SOURCE_SIZE:
                log(f"  - пропущен, слишком большой ({len(raw)} > {MAX_SOURCE_SIZE}): {f}")
                continue
            g = good_configs(raw)
            add(g)
            total += len(g)
        log(f"[репо] {src}: файлов {len(files)}, конфигов {total}")

    # 2. каналы -> конфиги из постов + ссылки на подписки
    new_urls = []
    for ref in load_lines(CHANNELS_FILE):
        ch = channel_name(ref)
        if not ch:
            log(f"[канал] {ref}: пропущено (приватная ссылка или неверный формат)")
            continue
        raw_cfgs, urls = scrape_channel(ch)
        g = good_configs(raw_cfgs)
        add(g)
        cand_urls = [u for u in dict.fromkeys(clean_url(x) for x in urls) if useful_url(u)]
        new_urls += [u for u in cand_urls if u not in subs and u not in ignored]
        log(f"[канал] {ch}: конфигов {len(g)}, ссылок {len(cand_urls)}")

    # 3. подписки: из ботов (всегда) + найденные ранее рабочие + немного новых из каналов — как клиент Happ
    bots = load_bot_subs()
    fresh = [u for u in dict.fromkeys(new_urls) if u not in bots][:MAX_NEW_SUB_URLS]
    to_fetch = list(dict.fromkeys(bots + list(subs) + fresh))
    log(f"Подписок (Happ): {len(to_fetch)}, из них ботов {len(bots)}")
    for url in to_fetch:
        try:
            raw = configs_from_body(fetch_as_happ(url))
            if url not in bots and len(raw) > MAX_SOURCE_SIZE:
                log(f"  - пропущена, слишком большая ({len(raw)} > {MAX_SOURCE_SIZE}): {urlsplit(url).netloc}")
                raw = []
            g = good_configs(raw)
        except Exception as e:
            g = []
            log(f"  ! {urlsplit(url).netloc}: {e}")
        s = subs.get(url)
        if g:
            add(g)
            subs[url] = {"first_seen": (s or {}).get("first_seen", ts), "last_ok": ts, "fails": 0, "count": len(g)}
        elif s is not None:
            s["fails"] += 1
            if s["fails"] >= SUB_MAX_FAILS and url not in bots:
                del subs[url]
                ignored.add(url)
        elif url not in bots:
            ignored.add(url)         # ссылка из поста, конфигов не отдала — больше не трогаем
        log(f"  {urlsplit(url).netloc}: конфигов {len(g)}")

    if not candidates:
        log("! Источники ничего не дали, проверяем только накопленное")

    # 4. слияние с историей
    new_keys = [k for k in candidates if k not in cfgs and hkey(k) not in dead][:MAX_NEW_PER_RUN]
    for k in new_keys:
        e = dict(candidates[k])
        e.update(first_seen=ts, last_ok=None, fails=0, ping_ms=None)
        cfgs[k] = e
    log(f"Новых: {len(new_keys)}, всего к проверке: {len(cfgs)}")

    # 5. глобальная проверка
    results = check_all(list(cfgs.values()))
    alive_now = sum(1 for v in results.values() if v[0] is not None)
    log(f"Живых сейчас: {alive_now} из {len(results)}")
    if results and alive_now == 0:
        log("! Никто не ответил — похоже на сбой сети раннера. Файлы не меняю.")
        return

    # вторая стадия: TLS-рукопожатие для tls/reality-конфигов
    probe = [k for k, (p, ip) in results.items() if p is not None and ip and cfgs[k].get("tls_sni")]
    if probe:
        with cf.ThreadPoolExecutor(max_workers=WORKERS) as pool:
            oks = dict(zip(probe, pool.map(
                lambda k: tls_probe(results[k][1], cfgs[k]["port"], cfgs[k]["tls_sni"]), probe)))
        passed = sum(oks.values())
        log(f"TLS-рукопожатие: прошли {passed} из {len(probe)}")
        if len(probe) >= 50 and passed < 0.3 * len(probe):
            log("! TLS-стадия отсеяла подозрительно много — похоже на сбой, в этот запуск игнорирую её")
        else:
            for k, ok in oks.items():
                if not ok:
                    results[k] = (None, results[k][1])

    for k, (ping, ip) in results.items():
        e = cfgs[k]
        if ping is not None:
            if e["last_ok"] is None or e["fails"]:
                e["last_ok"] = ts           # меняем только при изменении статуса — меньше шума в git
            e["fails"] = 0
            e["ping_ms"] = max(PING_STEP_MS, int(round(ping / PING_STEP_MS)) * PING_STEP_MS) if ping else 0
            if ip != e.get("ip"):
                e["ip"] = ip
                e.pop("geo", None)       # IP сменился — страну определим заново
        else:
            e["fails"] += 1
            e["ping_ms"] = None
            if e["last_ok"] is None or e["fails"] >= MAX_FAILS:
                del cfgs[k]
                dead[hkey(k)] = now_h

    alive = [e for e in cfgs.values() if e["fails"] == 0]

    # 6. страна/хостинг по IP самого конфига (только для тех, у кого ещё нет)
    need = [e["ip"] for e in alive if e.get("ip") and not e.get("geo")]
    if need:
        geo = geo_lookup(need)
        miss = [ip for ip in need if ip not in geo]
        if miss:
            log(f"Геолокация: ip-api не ответил для {len(miss)}, пробую запасной сервис")
            geo.update(geo_fallback(miss))
        for e in alive:
            if not e.get("geo") and e.get("ip") in geo:
                e["geo"] = geo[e["ip"]]

    # без страны не публикуем (иначе «🌐 Неизвестно»); исключение — если геолокация недоступна почти целиком
    with_geo = [e for e in alive if e.get("geo")]
    if len(with_geo) >= 0.5 * len(alive):
        alive = with_geo
    else:
        log("! Геолокация почти не сработала — публикую без стран")

    # один конфиг на (ip, порт, протокол): одинаковые серверы под разными именами только засоряют список
    seen_srv, uniq = set(), []
    for e in sorted(alive, key=lambda e: (e["first_seen"], e["key"])):
        srv = (e.get("ip"), e["port"], e["scheme"])
        if srv not in seen_srv:
            seen_srv.add(srv)
            uniq.append(e)
    alive = uniq

    if MAX_PUBLISH:
        alive.sort(key=lambda e: (e["ping_ms"] or 150, e["key"]))
        alive = alive[:MAX_PUBLISH]

    # 7. переименование: страна [номер] хостинг; номер стабилен (по времени появления конфига)
    ordered = sorted(alive, key=lambda e: ((e.get("geo") or ["", "Неизвестно", ""])[1], e["first_seen"], e["key"]))
    counters, lines = {}, []
    for e in ordered:
        cc, country, org = e.get("geo") or ["", "Неизвестно", ""]
        counters[country] = counters.get(country, 0) + 1
        name = f"{flag(cc)} {country}"
        if NUMBERING:
            name += f" {counters[country]}"
        if org:
            name += f" {org}"
        lines.append(build_link(e, name))

    OUT_TXT.write_text("\n".join(header_lines() + lines) + "\n", encoding="utf-8", newline="\n")
    st["ignored"] = sorted(ignored)
    STATE_FILE.write_text(dump_state(st), encoding="utf-8")
    log(f"Готово: опубликовано {len(lines)}, в истории {len(cfgs)}, подписок {len(subs)}")


if __name__ == "__main__":
    main()
