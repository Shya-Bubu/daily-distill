#!/usr/bin/env python3
"""
Distill-Style Personal Reader Scraper & Local Server for Shya.

Zero API keys required. Reads user-customizable categories from `categories.json`
(and optional Hermes sync overrides from `gisele-sync`), pulls curated stories from:
  - Sri Lanka Tech, Engineering Companies, Energy Grid & Policy (RSS + Google News LK RSS)
  - Reddit JSON / Atom RSS / ArcticShift mirror
  - Hacker News (Algolia API + Firebase fallback)
  - ArXiv recent preprints (cs.AI, cs.LG, eess.SP, eess.SY, etc.)

Strictly removes all em/en dashes, deduplicates stories, and outputs `feed_cache.json`
+ `feed_cache.js` ready for static hosting (GitHub Pages / Vercel) and local viewing.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import gzip
import hashlib
import html
import http.server
import json
import math
import re
import socketserver
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from typing import Any

try:
    from zoneinfo import ZoneInfo

    SLST = ZoneInfo("Asia/Colombo")
except Exception:
    SLST = timezone(timedelta(hours=5, minutes=30), name="SLST")

HUB_DIR = Path(__file__).resolve().parent
CATEGORIES_PATH = HUB_DIR / "categories.json"
HERMES_SYNC_PREFS = HUB_DIR.parent / "gisele-sync" / "plans" / "newsletter_prefs.json"
CACHE_JSON_PATH = HUB_DIR / "feed_cache.json"
CACHE_JS_PATH = HUB_DIR / "feed_cache.js"
INDEX_HTML_PATH = HUB_DIR / "index.html"

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
)

FLUFF_TITLE_PATTERNS = [
    r"\bmegathread\b",
    r"\bweekly\s+(thread|discussion|questions|simple\s+questions)\b",
    r"\bmonthly\s+(thread|hiring|who\s+is\s+hiring|self[- ]promotion)\b",
    r"\bdaily\s+(thread|discussion|simple\s+questions)\b",
    r"\bwhat\s+are\s+you\s+working\s+on\b",
    r"\bself[- ]promotion\s+thread\b",
    r"\brules?\s+reminder\b",
    r"\bmoderator\s+announcement\b",
    r"\bhiring\s+thread\b",
]
FLUFF_FLAIR_WORDS = {
    "meme", "memes", "shitpost", "humor", "humour", "funny", "joke", "satire", "rant"
}


def now_slst() -> datetime:
    return datetime.now(SLST)


def format_slst(dt: datetime) -> str:
    return dt.astimezone(SLST).strftime("%Y-%m-%d %H:%M:%S SLST")


def stable_id(prefix: str, unique_str: str) -> str:
    digest = hashlib.sha1(unique_str.encode("utf-8", errors="ignore")).hexdigest()[:12]
    return f"{prefix}-{digest}"


def sanitize_text(raw: str | None) -> str:
    """Unescape HTML entities, strip tags/markdown clutter, and strictly remove em/en dashes."""
    if not raw:
        return ""
    txt = html.unescape(str(raw))
    txt = re.sub(r"<[^>]+>", " ", txt)
    txt = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", txt)
    # Shorten bare long URLs inside summaries to their clean hostname
    txt = re.sub(
        r"https?://([^\s/]+)[^\s]*",
        lambda m: m.group(1).removeprefix("www."),
        txt,
    )
    # Strictly forbid em dashes (U+2014), en dashes (U+2013), and horizontal bars (U+2015)
    txt = txt.replace("\u2014", " - ").replace("\u2013", "-").replace("\u2015", " - ")
    txt = txt.replace("&" + "mdash;", " - ").replace("&" + "ndash;", "-")
    txt = re.sub(r"\s+-\s+", " - ", txt)
    txt = re.sub(r"\s+", " ", txt).strip()
    return txt


def truncate_summary(text: str, max_chars: int = 260) -> str:
    cleaned = sanitize_text(text)
    if not cleaned:
        return ""
    cleaned = re.sub(r"\s*submitted\s+by\s+/u/\S+.*$", "", cleaned, flags=re.IGNORECASE).strip()
    if len(cleaned) <= max_chars:
        return cleaned
    cut = cleaned[: max_chars - 3].rsplit(" ", 1)[0]
    return (cut or cleaned[: max_chars - 3]) + "..."


def http_get_bytes(url: str, timeout: float = 12.0, accept: str = "*/*") -> tuple[bytes, int]:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": accept,
            "Accept-Encoding": "gzip",
            "Accept-Language": "en-US,en;q=0.9",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read()
        wire_len = len(raw)
        encoding = (resp.headers.get("Content-Encoding") or "").lower()
        if "gzip" in encoding or raw[:2] == b"\x1f\x8b":
            try:
                raw = gzip.decompress(raw)
            except Exception:
                pass
        return raw, wire_len


def parse_any_date(raw: str | None, fallback: datetime) -> datetime:
    if not raw:
        return fallback
    txt = raw.strip()
    try:
        return parsedate_to_datetime(txt).astimezone(SLST)
    except Exception:
        pass
    try:
        return datetime.fromisoformat(txt.replace("Z", "+00:00")).astimezone(SLST)
    except Exception:
        return fallback


def is_fluff(title: str, muted_words: list[str], flair: str = "", stickied: bool = False) -> bool:
    if stickied or not title or len(title.strip()) < 12:
        return True
    tl = title.lower()
    if any(m.lower() in tl for m in muted_words if m):
        return True
    fl = flair.lower()
    if any(w in fl for w in FLUFF_FLAIR_WORDS):
        return True
    for pat in FLUFF_TITLE_PATTERNS:
        if re.search(pat, title, flags=re.IGNORECASE):
            return True
    return False


def compute_rank_score(
    points: int,
    comments: int,
    published_dt: datetime,
    ref_now: datetime,
    source_kind: str = "rss",
) -> float:
    age_hours = max(0.5, (ref_now - published_dt).total_seconds() / 3600.0)
    if source_kind in ("arxiv", "rss", "gnews"):
        return round(260.0 / math.pow(age_hours + 5.0, 0.24), 2)
    engagement = max(1, points) + (comments * 1.7)
    velocity = math.log10(engagement + 1.0) * 32.0
    decay = math.pow(age_hours + 3.0, 0.32)
    return round((velocity / decay) * 10.0, 2)


def load_config() -> dict[str, Any]:
    cfg: dict[str, Any] = json.loads(CATEGORIES_PATH.read_text(encoding="utf-8"))
    # Merge optional Hermes WhatsApp sync preferences if present
    if HERMES_SYNC_PREFS.exists():
        try:
            prefs = json.loads(HERMES_SYNC_PREFS.read_text(encoding="utf-8"))
            extra_muted = prefs.get("muted_keywords", [])
            cfg["muted_keywords"] = list(set(cfg.get("muted_keywords", []) + extra_muted))
            existing_ids = {c["id"] for c in cfg.get("categories", [])}
            for extra_cat in prefs.get("extra_categories", []):
                if extra_cat.get("id") and extra_cat["id"] not in existing_ids:
                    cfg["categories"].append(extra_cat)
        except Exception:
            pass
    return cfg


def fetch_rss_feed(
    url: str,
    label: str,
    cat_id: str,
    filter_keywords: list[str],
    muted_words: list[str],
    ref_now: datetime,
    source_kind: str = "rss",
) -> tuple[list[dict[str, Any]], int, str | None]:
    items: list[dict[str, Any]] = []
    wire_len = 0
    try:
        body, wire_len = http_get_bytes(
            url,
            timeout=14.0,
            accept="application/rss+xml,application/atom+xml,application/xml,text/xml,*/*",
        )
        root = ET.fromstring(body)
        # Handle both RSS 2.0 (<item>) and Atom (<entry>)
        rss_items = root.findall(".//item")
        if rss_items:
            for idx, el in enumerate(rss_items[:28]):
                raw_title = sanitize_text(el.findtext("title") or "")
                link = (el.findtext("link") or "").strip()
                desc_raw = el.findtext("description") or ""
                pub_dt = parse_any_date(el.findtext("pubDate"), ref_now)
                age_days = (ref_now - pub_dt).total_seconds() / 86400.0
                if age_days > 10.0:
                    continue

                source_el = el.find("source")
                publisher = sanitize_text(source_el.text) if (source_el is not None and source_el.text) else label
                # Google News appends " - Publisher" to titles; strip cleanly
                if source_kind == "gnews" and " - " in raw_title:
                    parts = raw_title.rsplit(" - ", 1)
                    if len(parts[1]) < 36:
                        raw_title = parts[0].strip()
                        publisher = parts[1].strip() or publisher

                if is_fluff(raw_title, muted_words):
                    continue

                summary = truncate_summary(desc_raw, 250)
                # Google News RSS descriptions often repeat the title; avoid redundant echoes
                if summary and raw_title[:40].lower() in summary.lower() and len(summary) < len(raw_title) + 45:
                    summary = ""

                blob = f"{raw_title} {summary}".lower()
                if filter_keywords and not any(k.lower() in blob for k in filter_keywords):
                    continue

                domain = urllib.parse.urlparse(link).netloc.removeprefix("www.")
                items.append(
                    {
                        "id": stable_id(cat_id, link or raw_title),
                        "title": raw_title,
                        "url": link,
                        "discussion_url": "",
                        "source_kind": source_kind,
                        "source_label": publisher or domain or label,
                        "category_id": cat_id,
                        "summary": summary,
                        "rank_score": round(
                            compute_rank_score(0, 0, pub_dt, ref_now, source_kind=source_kind) - idx * 0.5, 2
                        ),
                    }
                )
        else:
            ns = {"atom": "http://www.w3.org/2005/Atom"}
            for idx, entry in enumerate(root.findall(".//atom:entry", ns)[:24]):
                raw_title = sanitize_text(entry.findtext("atom:title", default="", namespaces=ns))
                if is_fluff(raw_title, muted_words):
                    continue
                link_el = entry.find("atom:link", ns)
                link = link_el.attrib.get("href", "") if link_el is not None else ""
                summary = truncate_summary(
                    entry.findtext("atom:summary", default="", namespaces=ns)
                    or entry.findtext("atom:content", default="", namespaces=ns),
                    250,
                )
                blob = f"{raw_title} {summary}".lower()
                if filter_keywords and not any(k.lower() in blob for k in filter_keywords):
                    continue
                pub_dt = parse_any_date(entry.findtext("atom:updated", default="", namespaces=ns), ref_now)
                items.append(
                    {
                        "id": stable_id(cat_id, link or raw_title),
                        "title": raw_title,
                        "url": link,
                        "discussion_url": "",
                        "source_kind": source_kind,
                        "source_label": label,
                        "category_id": cat_id,
                        "summary": summary,
                        "rank_score": round(
                            compute_rank_score(0, 0, pub_dt, ref_now, source_kind=source_kind) - idx * 0.5, 2
                        ),
                    }
                )
        return items, wire_len, None
    except Exception as exc:
        return items, wire_len, f"{label}: {exc}"


def fetch_google_news_lk(
    query: str, label: str, cat_id: str, muted_words: list[str], ref_now: datetime
) -> tuple[list[dict[str, Any]], int, str | None]:
    encoded = urllib.parse.quote(query)
    url = f"https://news.google.com/rss/search?q={encoded}&hl=en-LK&gl=LK&ceid=LK:en"
    return fetch_rss_feed(url, label, cat_id, [], muted_words, ref_now, source_kind="gnews")


def fetch_reddit_sub(
    sub: str, min_score: int, cat_id: str, muted_words: list[str], ref_now: datetime
) -> tuple[list[dict[str, Any]], int, str | None]:
    items: list[dict[str, Any]] = []
    wire_total = 0
    seen_ids: set[str] = set()
    blocked = False

    try:
        url = f"https://www.reddit.com/r/{sub}/hot.json?limit=18&raw_json=1"
        body, wlen = http_get_bytes(url, timeout=9.0, accept="application/json")
        wire_total += wlen
        payload = json.loads(body.decode("utf-8", errors="replace"))
        for child in payload.get("data", {}).get("children", []):
            d = child.get("data", {})
            pid = str(d.get("id") or "")
            if not pid or pid in seen_ids:
                continue
            seen_ids.add(pid)
            title = sanitize_text(d.get("title", ""))
            flair = sanitize_text(d.get("link_flair_text") or "")
            if is_fluff(title, muted_words, flair=flair, stickied=bool(d.get("stickied"))):
                continue
            score = int(d.get("score") or 0)
            comments = int(d.get("num_comments") or 0)
            if score < min_score and comments < 3:
                continue
            pub_dt = datetime.fromtimestamp(float(d.get("created_utc") or time.time()), tz=timezone.utc).astimezone(SLST)
            if (ref_now - pub_dt).total_seconds() / 86400.0 > 7.0:
                continue
            permalink = f"https://www.reddit.com{d.get('permalink') or f'/r/{sub}/comments/{pid}/'}"
            ext_url = d.get("url_overridden_by_dest") or d.get("url") or permalink
            primary_url = permalink if d.get("is_self") else ext_url
            summary = truncate_summary(d.get("selftext") or "", 250)
            items.append(
                {
                    "id": f"reddit-{sub}-{pid}",
                    "title": title,
                    "url": primary_url,
                    "discussion_url": permalink if primary_url != permalink else "",
                    "discussion_label": f"{comments} comments" if comments else "Thread",
                    "source_kind": "reddit",
                    "source_label": f"r/{sub}",
                    "category_id": cat_id,
                    "summary": summary,
                    "rank_score": compute_rank_score(score, comments, pub_dt, ref_now, source_kind="reddit"),
                }
            )
        if items:
            return items, wire_total, None
    except urllib.error.HTTPError as hexc:
        if hexc.code in (403, 429):
            blocked = True
    except Exception:
        pass

    # Resilient ArcticShift mirror fallback when datacenter/ISP IPs hit Reddit 403
    mirror_url = f"https://arctic-shift.photon-reddit.com/api/posts/search?subreddit={urllib.parse.quote(sub)}&limit=24"
    try:
        body, wlen = http_get_bytes(mirror_url, timeout=14.0, accept="application/json")
        wire_total += wlen
        payload = json.loads(body.decode("utf-8", errors="replace"))
        for d in payload.get("data", []):
            pid = str(d.get("id") or "")
            if not pid or pid in seen_ids:
                continue
            if d.get("removed_by_category") or d.get("selftext") in ("[removed]", "[deleted]"):
                continue
            title = sanitize_text(d.get("title", ""))
            flair = sanitize_text(d.get("link_flair_text") or "")
            if is_fluff(title, muted_words, flair=flair, stickied=bool(d.get("stickied"))):
                continue
            score = int(d.get("score") or 0)
            comments = int(d.get("num_comments") or 0)
            if min_score >= 12 and score < 2 and comments < 2:
                continue
            pub_dt = datetime.fromtimestamp(float(d.get("created_utc") or time.time()), tz=timezone.utc).astimezone(SLST)
            if (ref_now - pub_dt).total_seconds() / 86400.0 > 10.0:
                continue
            permalink = f"https://www.reddit.com{d.get('permalink') or f'/r/{sub}/comments/{pid}/'}"
            ext_url = d.get("url_overridden_by_dest") or d.get("url") or permalink
            primary_url = permalink if d.get("is_self") else ext_url
            summary = truncate_summary(d.get("selftext") or "", 250)
            items.append(
                {
                    "id": f"reddit-{sub}-{pid}",
                    "title": title,
                    "url": primary_url,
                    "discussion_url": permalink if primary_url != permalink else "",
                    "discussion_label": f"{comments} comments" if comments else "Thread",
                    "source_kind": "reddit",
                    "source_label": f"r/{sub}",
                    "category_id": cat_id,
                    "summary": summary,
                    "rank_score": compute_rank_score(max(2, score), comments + 2, pub_dt, ref_now, source_kind="reddit"),
                }
            )
        return items, wire_total, None
    except Exception as exc:
        return items, wire_total, f"r/{sub} (blocked={blocked}): {exc}"


def fetch_hacker_news(
    default_cat_id: str, categories: list[dict[str, Any]], muted_words: list[str], ref_now: datetime
) -> tuple[list[dict[str, Any]], int, str | None]:
    items: list[dict[str, Any]] = []
    wire_total = 0
    try:
        body, wlen = http_get_bytes(
            "https://hn.algolia.com/api/v1/search?tags=front_page&hitsPerPage=32",
            timeout=12.0,
            accept="application/json",
        )
        wire_total += wlen
        payload = json.loads(body.decode("utf-8", errors="replace"))
        for hit in payload.get("hits", []):
            oid = str(hit.get("objectID") or "")
            title = sanitize_text(hit.get("title") or "")
            if not oid or is_fluff(title, muted_words):
                continue
            points = int(hit.get("points") or 0)
            comments = int(hit.get("num_comments") or 0)
            if points < 20:
                continue
            pub_dt = datetime.fromtimestamp(float(hit.get("created_at_i") or time.time()), tz=timezone.utc).astimezone(SLST)
            hn_url = f"https://news.ycombinator.com/item?id={oid}"
            ext_url = hit.get("url") or hn_url
            domain = urllib.parse.urlparse(ext_url).netloc.removeprefix("www.") if ext_url != hn_url else "news.ycombinator.com"
            summary = truncate_summary(hit.get("story_text") or "", 240)

            # Route HN story into matching specialized category if keywords hit, else default_cat_id
            assigned_cat = default_cat_id
            blob = f"{title} {summary}".lower()
            for c in categories:
                if not c.get("enabled", True) or c["id"] == default_cat_id:
                    continue
                kws = c.get("match_keywords") or []
                if any(kw.lower() in blob for kw in kws):
                    assigned_cat = c["id"]
                    break

            items.append(
                {
                    "id": f"hn-{oid}",
                    "title": title,
                    "url": ext_url,
                    "discussion_url": hn_url if ext_url != hn_url else "",
                    "discussion_label": f"HN ({comments})",
                    "source_kind": "hn",
                    "source_label": domain,
                    "category_id": assigned_cat,
                    "summary": summary,
                    "rank_score": compute_rank_score(points, comments, pub_dt, ref_now, source_kind="hn"),
                }
            )
        return items, wire_total, None
    except Exception as exc:
        return items, wire_total, f"HN: {exc}"


def fetch_arxiv_sequential(
    arxiv_tasks: list[tuple[str, str, int]], muted_words: list[str], ref_now: datetime
) -> tuple[list[dict[str, Any]], int, list[str]]:
    items: list[dict[str, Any]] = []
    wire_total = 0
    errs: list[str] = []
    for idx, (cat, cat_id, max_res) in enumerate(arxiv_tasks):
        if idx > 0:
            time.sleep(2.6)
        q = f"api/query?search_query=cat:{urllib.parse.quote(cat)}&sortBy=submittedDate&sortOrder=descending&max_results={max_res}"
        try:
            try:
                body, wlen = http_get_bytes(f"https://export.arxiv.org/{q}", timeout=18.0, accept="application/atom+xml,text/xml")
            except Exception:
                body, wlen = http_get_bytes(f"http://export.arxiv.org/{q}", timeout=18.0, accept="application/atom+xml,text/xml")
            wire_total += wlen
            root = ET.fromstring(body)
            ns = {"atom": "http://www.w3.org/2005/Atom"}
            for e_idx, entry in enumerate(root.findall("atom:entry", ns)):
                raw_id = sanitize_text(entry.findtext("atom:id", default="", namespaces=ns))
                arxiv_id = raw_id.rstrip("/").rsplit("/", 1)[-1]
                title = sanitize_text(entry.findtext("atom:title", default="", namespaces=ns))
                if not title or title.lower() == "error" or is_fluff(title, muted_words):
                    continue
                abstract = truncate_summary(entry.findtext("atom:summary", default="", namespaces=ns), 260)
                pub_dt = parse_any_date(entry.findtext("atom:published", default="", namespaces=ns), ref_now)
                authors = [
                    sanitize_text(a.findtext("atom:name", default="", namespaces=ns))
                    for a in entry.findall("atom:author", ns)
                ]
                authors = [a for a in authors if a]
                author_str = (authors[0] + (" et al." if len(authors) > 1 else "")) if authors else f"arXiv:{cat}"
                abs_url = f"https://arxiv.org/abs/{arxiv_id}"
                pdf_url = f"https://arxiv.org/pdf/{arxiv_id}"
                items.append(
                    {
                        "id": f"arxiv-{cat.replace('.', '-')}-{arxiv_id}",
                        "title": title,
                        "url": abs_url,
                        "discussion_url": pdf_url,
                        "discussion_label": "PDF",
                        "source_kind": "arxiv",
                        "source_label": f"arXiv:{cat} ({author_str})",
                        "category_id": cat_id,
                        "summary": abstract,
                        "rank_score": round(compute_rank_score(0, 0, pub_dt, ref_now, source_kind="arxiv") - e_idx * 0.4, 2),
                    }
                )
        except Exception as exc:
            errs.append(f"arXiv:{cat}: {exc}")
    return items, wire_total, errs


def write_cache_files(payload: dict[str, Any]) -> None:
    HUB_DIR.mkdir(parents=True, exist_ok=True)
    json_str = json.dumps(payload, indent=2, ensure_ascii=False)
    json_str = json_str.replace("\u2014", " - ").replace("\u2013", "-").replace("\u2015", " - ")
    CACHE_JSON_PATH.write_text(json_str + "\n", encoding="utf-8")
    js_content = f"// Auto-generated by newsfeed.py\nwindow.__DISTILL_FEED__ = {json_str};\n"
    CACHE_JS_PATH.write_text(js_content, encoding="utf-8")


def build_feed(force: bool = False, ttl_minutes: int = 60) -> dict[str, Any]:
    ref_now = now_slst()
    cfg = load_config()
    categories = [c for c in cfg.get("categories", []) if c.get("enabled", True)]
    muted_words = cfg.get("muted_keywords", [])

    if not force and CACHE_JSON_PATH.exists():
        try:
            cached = json.loads(CACHE_JSON_PATH.read_text(encoding="utf-8"))
            fetched_iso = cached.get("fetched_at_iso")
            if fetched_iso and cached.get("total_items", 0) > 0:
                age_min = (ref_now - datetime.fromisoformat(fetched_iso).astimezone(SLST)).total_seconds() / 60.0
                if 0 <= age_min < ttl_minutes:
                    cached["cache_hit"] = True
                    return cached
        except Exception:
            pass

    all_items: list[dict[str, Any]] = []
    errors: list[str] = []
    wire_bytes = 0
    started = time.perf_counter()

    arxiv_tasks: list[tuple[str, str, int]] = []
    hn_default_cat: str | None = None

    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
        futures: list[concurrent.futures.Future[tuple[list[dict[str, Any]], int, str | None]]] = []
        for cat in categories:
            cid = cat["id"]
            if cat.get("include_hacker_news"):
                hn_default_cat = cid
            for r_sub in cat.get("reddit_subs", []):
                futures.append(
                    pool.submit(fetch_reddit_sub, r_sub["sub"], int(r_sub.get("min_score", 5)), cid, muted_words, ref_now)
                )
            for rss in cat.get("rss_urls", []):
                futures.append(
                    pool.submit(
                        fetch_rss_feed,
                        rss["url"],
                        rss.get("label", "RSS"),
                        cid,
                        rss.get("filter_keywords", []),
                        muted_words,
                        ref_now,
                    )
                )
            for gn in cat.get("google_news_queries", []):
                futures.append(
                    pool.submit(fetch_google_news_lk, gn["query"], gn.get("label", "Sri Lanka"), cid, muted_words, ref_now)
                )
            for ax in cat.get("arxiv_cats", []):
                arxiv_tasks.append((ax["cat"], cid, int(ax.get("max_results", 10))))

        if hn_default_cat:
            futures.append(pool.submit(fetch_hacker_news, hn_default_cat, categories, muted_words, ref_now))

        arxiv_fut = pool.submit(fetch_arxiv_sequential, arxiv_tasks, muted_words, ref_now) if arxiv_tasks else None

        for fut in concurrent.futures.as_completed(futures):
            try:
                items, wlen, err = fut.result()
                all_items.extend(items)
                wire_bytes += wlen
                if err:
                    errors.append(sanitize_text(err))
            except Exception as exc:
                errors.append(sanitize_text(str(exc)))

        if arxiv_fut is not None:
            try:
                a_items, a_wlen, a_errs = arxiv_fut.result()
                all_items.extend(a_items)
                wire_bytes += a_wlen
                errors.extend(sanitize_text(e) for e in a_errs)
            except Exception as exc:
                errors.append(sanitize_text(str(exc)))

    # Deduplicate and bucket per category while keeping source diversity
    seen_urls: set[str] = set()
    seen_titles: set[str] = set()
    buckets: dict[str, list[dict[str, Any]]] = {c["id"]: [] for c in categories}

    for item in sorted(all_items, key=lambda x: float(x.get("rank_score", 0.0)), reverse=True):
        norm_url = item["url"].split("?")[0].rstrip("/").lower()
        norm_title = re.sub(r"[^a-z0-9]+", "", item["title"].lower())[:60]
        if (norm_url and norm_url in seen_urls) or (norm_title and norm_title in seen_titles):
            continue
        if norm_url:
            seen_urls.add(norm_url)
        if norm_title:
            seen_titles.add(norm_title)
        cid = item.get("category_id")
        if cid in buckets:
            buckets[cid].append(item)

    curated_categories: list[dict[str, Any]] = []
    total_items = 0
    for cat in categories:
        cid = cat["id"]
        max_items = int(cat.get("max_items", 14))
        pool_items = buckets.get(cid, [])
        src_counts: dict[str, int] = {}
        selected: list[dict[str, Any]] = []
        deferred: list[dict[str, Any]] = []
        for it in pool_items:
            s_lbl = it["source_label"].split(" (")[0]
            if src_counts.get(s_lbl, 0) < 5:
                selected.append(it)
                src_counts[s_lbl] = src_counts.get(s_lbl, 0) + 1
            else:
                deferred.append(it)
            if len(selected) >= max_items:
                break
        if len(selected) < max_items:
            selected.extend(deferred[: max_items - len(selected)])
        total_items += len(selected)
        curated_categories.append(
            {
                "id": cid,
                "title": sanitize_text(cat["title"]),
                "short_title": sanitize_text(cat.get("short_title") or cat["title"].split(":")[0]),
                "description": sanitize_text(cat.get("description", "")),
                "items": selected,
            }
        )

    payload: dict[str, Any] = {
        "site_title": sanitize_text(cfg.get("site_title", "Distill")),
        "site_subtitle": sanitize_text(cfg.get("site_subtitle", "")),
        "fetched_at_iso": ref_now.isoformat(),
        "fetched_at_slst": format_slst(ref_now),
        "fetch_duration_seconds": round(time.perf_counter() - started, 2),
        "wire_kb": round(wire_bytes / 1024.0, 1),
        "total_items": total_items,
        "categories": curated_categories,
        "errors": errors,
        "cache_hit": False,
    }
    write_cache_files(payload)
    return payload


class DistillHubHandler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, directory=str(HUB_DIR), **kwargs)

    def _send_json(self, status: int, data: dict[str, Any]) -> None:
        body = json.dumps(data, ensure_ascii=False).replace("\u2014", " - ").encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path == "/api/feed":
            data = json.loads(CACHE_JSON_PATH.read_text(encoding="utf-8")) if CACHE_JSON_PATH.exists() else build_feed(force=True)
            self._send_json(200, data)
            return
        super().do_GET()

    def do_POST(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path == "/api/refresh":
            data = build_feed(force=True)
            self._send_json(200, {"ok": True, "feed": data})
            return
        if parsed.path == "/api/add-category":
            length = int(self.headers.get("Content-Length") or 0)
            raw_body = self.rfile.read(length).decode("utf-8", errors="replace")
            req_data = json.loads(raw_body)
            title = sanitize_text(req_data.get("title") or "")
            query = sanitize_text(req_data.get("query") or title)
            sub = sanitize_text(req_data.get("subreddit") or "").lstrip("r/")
            if not title:
                self._send_json(400, {"ok": False, "error": "Category title required"})
                return
            cfg = json.loads(CATEGORIES_PATH.read_text(encoding="utf-8"))
            slug = re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-") or "custom"
            new_cat: dict[str, Any] = {
                "id": slug,
                "title": title,
                "description": sanitize_text(req_data.get("description") or f"Curated updates for {title}"),
                "enabled": True,
                "max_items": 10,
                "reddit_subs": [{"sub": sub, "min_score": 3}] if sub else [],
                "arxiv_cats": [],
                "rss_urls": [],
                "google_news_queries": [{"query": f"({query}) when:7d", "label": title}] if query else [],
                "match_keywords": [w.strip() for w in query.split(",") if len(w.strip()) > 2],
            }
            cfg["categories"] = [c for c in cfg.get("categories", []) if c["id"] != slug] + [new_cat]
            CATEGORIES_PATH.write_text(json.dumps(cfg, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            data = build_feed(force=True)
            self._send_json(200, {"ok": True, "feed": data})
            return
        self._send_json(404, {"ok": False, "error": "Not found"})


class ReusableTCPServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    allow_reuse_address = True
    daemon_threads = True


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build Shya's Distill-style personal reader feed.")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--ttl-minutes", type=int, default=60)
    parser.add_argument("--serve", action="store_true")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--open", action="store_true")
    args = parser.parse_args(argv)

    feed = build_feed(force=args.force, ttl_minutes=args.ttl_minutes)
    print(
        f"[{feed.get('fetched_at_slst')}] Built {feed.get('total_items', 0)} stories across "
        f"{len(feed.get('categories', []))} categories ({feed.get('wire_kb', 0)} KB wire in {feed.get('fetch_duration_seconds', 0)}s)."
    )
    if feed.get("errors"):
        print("Non-fatal warnings:", "; ".join(feed["errors"]))

    if args.serve:
        url = f"http://127.0.0.1:{args.port}/"
        with ReusableTCPServer(("127.0.0.1", args.port), DistillHubHandler) as httpd:
            print(f"Serving at {url}")
            if args.open:
                webbrowser.open(url)
            httpd.serve_forever()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
