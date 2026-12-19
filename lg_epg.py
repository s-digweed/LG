#!/usr/bin/env python3
"""
LG Channels (US) guide + playlist, with a rolling merge.

Why this exists: LG's schedule API only returns about 12 hours of programmes. A guide
that is simply overwritten on each run goes blank once that window runs out, and
GitHub's "every 6 hours" schedules often fire 9-12 hours apart. So each run here:

  1. fetches the current window from LG,
  2. merges it into the previous guide: fresh data wins wherever it has programmes,
     earlier runs' future programmes are kept everywhere else (including channels that
     dropped out of one response), and anything that ended over KEEP_PAST_H ago is dropped,
  3. refuses to publish a broken fetch (nothing returned, or far fewer channels than
     last time), so a bad run never blanks the guide.

Outputs (repo root): lg_us.xml.gz (flat XMLTV, no indentation) and lg_us.m3u.
Channel ids are LG's own channelId, the same tvg-ids as BuddyChewChew's playlist.
"""
import base64
import gzip
import html
import json
import os
import re
import sys
import time
import zlib
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from urllib.parse import urlsplit, urlunsplit

import requests

API_URL = "https://api.lgchannels.com/api/v1.0/schedulelist"
COUNTRY, LANG = "US", "en"
OUT_XML_GZ = "lg_us.xml.gz"
OUT_M3U = "lg_us.m3u"
OUT_FIELDS = "lg_fields.json"   # every field LG sends, with an example: shows what data there is
KEEP_PAST_H = 6            # keep programmes that ended up to this many hours ago
MIN_CHANNEL_RATIO = 0.5    # a fetch with < 50% of last run's channels counts as failed

HEADERS = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                   "(KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"),
    "Accept": "application/json, text/plain, */*",
    "Referer": "https://channel-lineup.lgchannels.com/",
    "Origin": "https://channel-lineup.lgchannels.com",
    "x-device-country": COUNTRY,
    "x-device-language": LANG,
}

REPO = os.environ.get("GITHUB_REPOSITORY", "s-digweed/LG-Channels")
BRANCH = os.environ.get("GITHUB_REF_NAME", "main")
EPG_URL = f"https://raw.githubusercontent.com/{REPO}/{BRANCH}/{OUT_XML_GZ}"

NOW = datetime.now(timezone.utc)
FIELDS = {"channel": {}, "programme": {}}


# ── text clean-up (IPTVBoss chokes on control characters, U+FFFD, zero-width spaces, BOMs) ──
_BAD_CHARS = re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\ufffd\u200b-\u200d\u2060\ufeff\u00ad\ufffe\uffff\ud800-\udfff]")

def tidy(text):
    if not text:
        return ""
    t = str(text)
    if "&" in t:
        t = html.unescape(t)
    t = _BAD_CHARS.sub("", t)
    t = re.sub(r'"{2,}', '"', t)                       # ""quoted"" -> "quoted"
    t = re.sub(r"\s*-{2,3}\s*", " — ", t)         # "--" -> " — "
    t = re.sub(r"[ \t]{2,}", " ", t)
    return t.strip()


# ── fetch ──
def fetch():
    for attempt in range(1, 4):
        try:
            r = requests.get(API_URL, headers=HEADERS, timeout=45)
            if r.status_code == 200:
                try:
                    return r.json()
                except ValueError:
                    try:                                # some responses come base64 + zlib packed
                        return json.loads(zlib.decompress(base64.b64decode(r.text)))
                    except Exception as e:
                        print(f"  attempt {attempt}: undecodable body ({e})")
            else:
                print(f"  attempt {attempt}: HTTP {r.status_code}")
        except requests.RequestException as e:
            print(f"  attempt {attempt}: {e}")
        time.sleep(5 * attempt)
    return None


def parse_time(s):
    """LG ISO time -> aware UTC datetime (handles Z, offsets and milliseconds)."""
    if not s:
        return None
    s = s.strip().replace("Z", "+00:00")
    try:
        dt = datetime.fromisoformat(s)
    except ValueError:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def xmltv_time(dt):
    return dt.strftime("%Y%m%d%H%M%S +0000")


def clean_stream(url):
    p = urlsplit(url)
    return urlunsplit((p.scheme, p.netloc, p.path, "", ""))


# Field names LG might use (the API isn't documented): first non-empty one wins.
SUB_KEYS = ("episodeTitle", "episodeName", "episodeNm", "subTitle", "subtitle", "secondaryTitle")
SEASON_KEYS = ("seasonNumber", "seasonNo", "seasonNum", "season")
EP_KEYS = ("episodeNumber", "episodeNo", "episodeNum", "episode")
RATING_KEYS = ("ratingCode", "rating", "parentalRating", "contentRating", "tvRating")
GENRE_KEYS = ("genreName", "genre", "genres", "category")
YEAR_KEYS = ("releaseYear", "productionYear", "year", "releaseDate")
_SE_IN_TITLE = re.compile(r"^(.*?)[\s:\-]+S(\d{1,2})\s*E(\d{1,3})(?:[\s:\-]+(.*))?$", re.I)   # "Show S2 E5 - Name"

def pick(d, keys):
    for k in keys:
        v = d.get(k)
        if isinstance(v, list):
            v = ", ".join(str(x.get("name") if isinstance(x, dict) else x) for x in v if x)
        if isinstance(v, dict):
            v = v.get("name") or v.get("value") or ""
        if v not in (None, "", 0, "0"):
            return str(v).strip()
    return ""

def num(v):
    m = re.search(r"\d+", v or "")
    return int(m.group(0)) if m else None

def note_fields(store, obj):
    for k, v in obj.items():
        if isinstance(v, (list, dict)) and k in ("programs", "channels"):
            continue
        if k not in store or store[k] in (None, "", [], {}):
            store[k] = v if not isinstance(v, str) else v[:200]

def channels_from_api(data):
    """-> {channel_id: {"name", "logo", "group", "url", "progs": [dict]}}"""
    out = {}
    for cat in (data or {}).get("categories") or []:
        group = tidy(cat.get("categoryName")) or "General"
        for ch in cat.get("channels") or []:
            cid = (ch.get("channelId") or "").strip()
            if not cid or cid in out:
                continue
            note_fields(FIELDS["channel"], ch)
            progs = []
            for p in ch.get("programs") or []:
                note_fields(FIELDS["programme"], p)
                a, b = parse_time(p.get("startDateTime")), parse_time(p.get("endDateTime"))
                if not a or not b or b <= a:
                    continue
                title = tidy(p.get("programTitle") or p.get("title")) or tidy(ch.get("channelName")) or "No Title"
                sub = tidy(pick(p, SUB_KEYS))
                season, ep = num(pick(p, SEASON_KEYS)), num(pick(p, EP_KEYS))
                m = _SE_IN_TITLE.match(title)
                if m and not ep:                                  # S/E packed into the title
                    title, season, ep = m.group(1).strip(), int(m.group(2)), int(m.group(3))
                    sub = sub or tidy(m.group(4) or "")
                if sub and sub.lower() == title.lower():
                    sub = ""
                genre = tidy(pick(p, GENRE_KEYS)) or group
                year = (re.search(r"(?:19|20)\d\d", pick(p, YEAR_KEYS)) or [None])[0]
                is_movie = bool(re.search(r"movie|film", genre, re.I)) and not ep
                if is_movie and year and not re.search(r"\((?:19|20)\d\d\)$", title):
                    title = f"{title} ({year})"                   # house rule: films carry their year
                progs.append({"start": a, "stop": b, "title": title,
                              "sub": "" if is_movie else sub,
                              "season": None if is_movie else season, "ep": None if is_movie else ep,
                              "desc": tidy(p.get("description")),
                              "rating": tidy(pick(p, RATING_KEYS)),
                              "icon": (p.get("imageUrl") or p.get("programImg") or "").strip(),
                              "category": genre})
            logo = (ch.get("channelLogoUrl") or ch.get("logoUrl") or ch.get("channelLogo") or "").strip()
            if not logo and progs:
                logo = progs[0]["icon"]
            out[cid] = {"name": tidy(ch.get("channelName")) or cid, "logo": logo, "group": group,
                        "url": clean_stream((ch.get("mediaStaticUrl") or "").strip()), "progs": progs}
    return out


# ── previous guide (for the rolling merge) ──
def load_previous():
    if not os.path.exists(OUT_XML_GZ):
        return {}, {}
    try:
        with gzip.open(OUT_XML_GZ, "rb") as f:
            root = ET.fromstring(f.read())
    except Exception as e:
        print(f"  previous guide unreadable ({e}); starting fresh")
        return {}, {}
    chans, progs = {}, {}
    for c in root.findall("channel"):
        icon = c.find("icon")
        chans[c.get("id")] = {"name": c.findtext("display-name") or c.get("id"),
                              "logo": icon.get("src") if icon is not None else "",
                              "group": "", "url": "", "progs": []}
    for p in root.findall("programme"):
        season = ep = None
        ns = next((e.text for e in p.findall("episode-num") if e.get("system") == "xmltv_ns" and e.text), "")
        m = re.match(r"\s*(\d*)\s*\.\s*(\d*)", ns)
        if m:
            season = int(m.group(1)) + 1 if m.group(1) else None
            ep = int(m.group(2)) + 1 if m.group(2) else None
        a = datetime.strptime(p.get("start")[:14], "%Y%m%d%H%M%S").replace(tzinfo=timezone.utc)
        b = datetime.strptime(p.get("stop")[:14], "%Y%m%d%H%M%S").replace(tzinfo=timezone.utc)
        icon = p.find("icon")
        progs.setdefault(p.get("channel"), []).append({
            "start": a, "stop": b, "title": p.findtext("title") or "", "sub": p.findtext("sub-title") or "",
            "season": season, "ep": ep, "desc": p.findtext("desc") or "",
            "rating": p.findtext("rating/value") or "",
            "icon": icon.get("src") if icon is not None else "", "category": p.findtext("category") or ""})
    return chans, progs


def merge(new, old_chans, old_progs):
    cutoff = NOW - timedelta(hours=KEEP_PAST_H)
    merged = {}
    for cid in list(new) + [c for c in old_chans if c not in new]:
        ch = dict(new.get(cid) or old_chans[cid])
        fresh = (new.get(cid) or {}).get("progs") or []
        keep = []
        if fresh:
            lo, hi = min(p["start"] for p in fresh), max(p["stop"] for p in fresh)
            keep = [p for p in old_progs.get(cid, []) if p["stop"] <= lo or p["start"] >= hi]
        else:
            keep = list(old_progs.get(cid, []))
        allp = sorted(keep + fresh, key=lambda p: p["start"])
        # drop overlaps (fresh data already won its range) and old programmes
        tidy_list, last_stop = [], None
        for p in allp:
            if p["stop"] <= cutoff:
                continue
            if last_stop and p["start"] < last_stop:
                continue
            tidy_list.append(p); last_stop = p["stop"]
        ch["progs"] = tidy_list
        if tidy_list:
            merged[cid] = ch
    return merged


# ── write ──
def xs(v):
    """Every value written to the guide, URLs and ids included: XML 1.0-illegal characters dropped
    (never replaced with U+FFFD). Titles etc. are already clean via tidy(); this covers the rest."""
    return _BAD_CHARS.sub("", str(v or ""))

def write_xml(chans):
    tv = ET.Element("tv", {"generator-info-name": "lg-channels-rolling-epg"})
    for cid, ch in chans.items():
        c = ET.SubElement(tv, "channel", {"id": xs(cid)})
        ET.SubElement(c, "display-name").text = xs(ch["name"])
        if ch["logo"]:
            ET.SubElement(c, "icon", {"src": xs(ch["logo"])})
    for cid, ch in chans.items():
        for p in ch["progs"]:
            e = ET.SubElement(tv, "programme", {"start": xmltv_time(p["start"]),
                                                "stop": xmltv_time(p["stop"]), "channel": xs(cid)})
            ET.SubElement(e, "title", {"lang": "en"}).text = xs(p["title"])
            if p.get("sub"):
                ET.SubElement(e, "sub-title", {"lang": "en"}).text = xs(p["sub"])
            if p["desc"]:
                ET.SubElement(e, "desc", {"lang": "en"}).text = xs(p["desc"])
            if p["category"]:
                ET.SubElement(e, "category", {"lang": "en"}).text = xs(p["category"])
            if p["icon"]:
                ET.SubElement(e, "icon", {"src": xs(p["icon"])})
            if p.get("ep"):                                       # house format: "S03 E07" + xmltv_ns
                s_, e_ = p.get("season"), p["ep"]
                ET.SubElement(e, "episode-num", {"system": "xmltv_ns"}).text = \
                    f"{(s_ - 1) if s_ else ''}.{e_ - 1}."
                ET.SubElement(e, "episode-num", {"system": "onscreen"}).text = \
                    (f"S{s_:02d} E{e_:02d}" if s_ else f"E{e_:02d}")
            if p.get("rating"):
                r = ET.SubElement(e, "rating")
                ET.SubElement(r, "value").text = xs(p["rating"])
    body = b'<?xml version="1.0" encoding="UTF-8"?>' + ET.tostring(tv, encoding="utf-8")   # flat: no indentation
    with gzip.open(OUT_XML_GZ + ".tmp", "wb", compresslevel=9) as f:
        f.write(body)
    os.replace(OUT_XML_GZ + ".tmp", OUT_XML_GZ)


def write_m3u(new):
    lines = [f'#EXTM3U x-tvg-url="{EPG_URL}"']
    for cid, ch in sorted(new.items(), key=lambda kv: (kv[1]["group"].lower(), kv[1]["name"].lower())):
        if not ch["url"]:
            continue
        name = ch["name"].replace(",", " ")
        lines.append(f'#EXTINF:-1 tvg-id="{xs(cid)}" tvg-name="{name}" tvg-logo="{xs(ch["logo"])}" '
                     f'group-title="{ch["group"]}",{name}')
        lines.append(ch["url"])
    with open(OUT_M3U, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def main():
    print(f"LG Channels {COUNTRY}: fetching {API_URL}")
    data = fetch()
    new = channels_from_api(data)
    old_chans, old_progs = load_previous()
    with_progs = sum(1 for c in new.values() if c["progs"])
    print(f"  API: {len(new)} channels, {with_progs} with programmes; previous guide: {len(old_chans)} channels")
    if with_progs == 0:
        print("ERROR: no programme data; keeping the previous guide")
        sys.exit(1)
    if old_chans and with_progs < MIN_CHANNEL_RATIO * len(old_chans):
        print(f"ERROR: only {with_progs} channels vs {len(old_chans)} last run; keeping the previous guide")
        sys.exit(1)
    with open(OUT_FIELDS, "w", encoding="utf-8") as f:
        json.dump(FIELDS, f, ensure_ascii=False, indent=1, sort_keys=True, default=str)
    print(f"  LG programme fields: {', '.join(sorted(FIELDS['programme']))}")
    merged = merge(new, old_chans, old_progs)
    write_xml(merged)
    write_m3u(new)
    ends = sorted(max(p["stop"] for p in ch["progs"]) for ch in merged.values())
    hrs = lambda dt: (dt - NOW).total_seconds() / 3600
    print(f"  wrote {OUT_XML_GZ}: {len(merged)} channels, "
          f"{sum(len(c['progs']) for c in merged.values())} programmes; guide runs out in "
          f"{hrs(ends[0]):.1f} h (earliest channel) / {hrs(ends[len(ends) // 2]):.1f} h (median)")
    print(f"  wrote {OUT_M3U}: {sum(1 for c in new.values() if c['url'])} streams")
    allp = [p for c in merged.values() for p in c["progs"]]
    print(f"  with sub-title: {sum(1 for p in allp if p.get('sub'))}, with S/E: "
          f"{sum(1 for p in allp if p.get('ep'))}, with rating: {sum(1 for p in allp if p.get('rating'))} "
          f"of {len(allp)}")


if __name__ == "__main__":
    main()
