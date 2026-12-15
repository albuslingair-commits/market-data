#!/usr/bin/env python3
"""
build_market_data.py
Free daily US market data for Mr L's close brief. Runs on GitHub Actions after the US close.

Writes into data/:
  rs_stocks.csv     Full US-stock RS ranking. Same columns, same RS math as Fred6725's rs-log file
                    (40% 3m + 20% 6m + 20% 9m + 20% 12m vs SPY, percentiles by qcut), plus 4 extra
                    columns at the end: Date (that stock's last bar), Name, Country, 52WkHigh.
  index_volume.csv  Daily OHLCV for ^NYA, ^GSPC, ^IXIC (+ SPY, QQQ, ^VIX, ^RUT), last ~300 sessions,
                    with % change, volume vs prior session, volume vs 50-day median and a status flag.
                    ^RUT volume is flagged "unreliable" (Yahoo copies the NYSE figure into it).
  distribution_days.csv  One row per session for the S&P 500 (^GSPC % change, NYSE Composite
                    volume, SPY volume as a cross-check) and the Nasdaq Composite (^IXIC % change
                    and volume): dd = DD / no / pending, vol_status = final / provisional /
                    unsettled / missing.
  baskets.csv       One row per member per session for the custom baskets and the top 15 industry
                    groups (close, % 1d / 5d / 21d, RS, % off high, volume tag). Keeps 130 sessions.
  groups.csv        One row per group per session: median RS, 5-session RS change, leaders, today's
                    group move, members down/up 5%+, health flag. Keeps 130 sessions.
  ticker_info.csv   Sector / industry / shares cache. Seeded once from Fred6725's public cache,
                    then refreshed from Yahoo a slice at a time (new listings first).
  meta.json         Session date, coverage, warnings. Read this first to know if the files are fresh.

Prices come from Yahoo Finance's public chart endpoint (free, no key). RS method adapted from
https://github.com/Fred6725/relative-strength (Apache-2.0), itself from skyte/rs-log.

Usage:
  python build_market_data.py                      normal run
  python build_market_data.py --info-refresh 3000  bigger sector/industry refresh (bootstrap)
  python build_market_data.py --limit 300          quick test on the first 300 tickers
"""

import argparse
import datetime as dt
import json
import math
import os
import random
import re
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from zoneinfo import ZoneInfo

import numpy as np
import pandas as pd

try:
    from curl_cffi import requests as http  # browser-like TLS, Yahoo is friendlier to it
    HTTP_KW = {"impersonate": "chrome"}
except ImportError:  # plain requests still works most days
    import requests as http
    HTTP_KW = {}

# ─────────────────────────────────────────────────────────────────────────────
# SETTINGS: edit these
# ─────────────────────────────────────────────────────────────────────────────

# Custom theme baskets (same members as the close brief). Edit freely.
BASKETS = {
    "Cybersecurity": ["PANW", "CRWD", "ZS", "NET", "OKTA", "FTNT", "S", "CYBR", "NTSK", "QLYS",
                      "TENB", "RPD", "CHKP", "VRNS", "GEN", "SAIL", "RBRK", "AKAM"],
    "Memory and storage": ["MU", "WDC", "STX", "SNDK", "PSTG", "NTAP"],
    "Semiconductor equipment": ["AMAT", "LRCX", "KLAC", "ASML", "TER", "ONTO"],
    "AI data centers and neoclouds": ["CRWV", "NBIS", "IREN", "WULF", "CIFR", "APLD", "CORZ"],
    "Optics": ["LITE", "COHR", "AAOI", "CIEN", "FN", "GLW"],
    "Power and grid for AI": ["VRT", "ETN", "GEV", "BE", "PWR", "VST", "CEG"],
    "Oil tankers": ["FRO", "DHT", "INSW", "STNG", "TRMD", "TNK", "NAT", "TEN", "ECO", "HAFN", "ASC"],
}

# Index file symbols (Yahoo symbols). ^NYA = NYSE Composite (IBD's S&P volume proxy).
INDEX_SYMBOLS = ["^NYA", "^GSPC", "^IXIC", "SPY", "QQQ", "^VIX", "^RUT"]

# Volume rules (Mr L, 15 Dec 2026). S&P 500 distribution days use NYSE Composite volume
# (^NYA; Yahoo gives ^GSPC the same figure once it settles), the IBD-style proxy. Nasdaq days use
# ^IXIC volume. SPY volume is kept beside the S&P rows as a cross-check only, never the test.
# ^RUT carries a copy of the NYSE figure, not its own volume, so it is flagged "unreliable".
DD_DROP_PCT = -0.2   # distribution day: close down MORE than 0.2% on higher volume than prior day
# Yahoo's same-evening index volume is often partial (11 Dec 2026: NYSE first 3.64B, then 6.41B;
# Nasdaq 9.73B, then 10.77B). A session's volume counts as final only once it was fetched on a
# later ET date (the 12:20 UTC next-morning run); until then it is "provisional".

REFERENCE = "SPY"            # RS benchmark, same as Fred6725
TOP_GROUPS = 15              # industry groups written to baskets.csv
GROUP_MIN_LIQUID = 5         # a file industry needs this many liquid names to be ranked
GROUP_MAX_MEMBERS = 12       # price-check the 12 largest liquid members of each industry
HISTORY_SESSIONS = 130       # rows kept in baskets.csv / groups.csv
INDEX_SESSIONS = 300         # rows kept per symbol in index_volume.csv
INFO_REFRESH_PER_RUN = 200   # sector/industry/shares refreshed per run (oldest first)
WORKERS = 6                  # parallel price requests
MAX_REQ_PER_SEC = 12         # polite pacing for Yahoo

# Mr L's liquidity filter
LIQ_MIN_MCAP = 2e9
LIQ_MIN_PRICE = 10
LIQ_MIN_DOLLAR_VOL = 25e6
LIQ_MIN_SHARES = 500_000

DATA_DIR = "data"
ET = ZoneInfo("America/New_York")
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                    "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"}
NASDAQ_LIST_URLS = ["https://www.nasdaqtrader.com/dynamic/SymDir/nasdaqtraded.txt",
                    "https://ftp.nasdaqtrader.com/SymbolDirectory/nasdaqtraded.txt"]
FRED_INFO_URL = ("https://raw.githubusercontent.com/Fred6725/relative-strength/main/"
                 "data_persist/ticker_info.json")
CHART_URL = "https://query2.finance.yahoo.com/v8/finance/chart/{}"

RS_COLUMNS = ["Rank", "Ticker", "Sector", "Industry", "Exchange", "Relative Strength", "Percentile",
              "1M_RS_Percentile", "3M_RS_Percentile", "6M_RS_Percentile", "Price", "MarketCap",
              "Float", "ShortFloatPct", "PctFrom52WkHigh", "AvgVol10", "AvgVol30", "AvgVol50",
              "RevenueGrowth", "Date", "Name", "Country", "52WkHigh"]
INFO_COLUMNS = ["ticker", "name", "sector", "industry", "country", "quote_type", "shares",
                "float_shares", "short_pct_float", "revenue_growth", "info_source", "info_updated"]
EXCHANGES = {"Q": "NASDAQ", "N": "NYSE", "A": "NYSE AMERICAN", "P": "NYSE ARCA", "Z": "CBOE BZX",
             "V": "IEX"}
NON_COMMON = re.compile(r"warrant|\bunits?\b|\brights?\b|preferred|\bnotes?\b|debenture|"
                        r"%|trust preferred|subordinated", re.I)
UNKNOWN = {"", "n/a", "N/A", "unknown", "Unknown", "None", "nan"}

WARNINGS = []
NOTES = []


def log(msg):
    print(f"[{dt.datetime.now(dt.timezone.utc):%H:%M:%S}] {msg}", flush=True)


def warn(msg):
    WARNINGS.append(msg)
    log("WARNING: " + msg)


# ─────────────────────────────────────────────────────────────────────────────
# Universe
# ─────────────────────────────────────────────────────────────────────────────

def load_universe():
    """US-listed non-ETF, non-test common stocks from the Nasdaq Trader symbol directory."""
    text = None
    for url in NASDAQ_LIST_URLS:
        try:
            r = http.get(url, headers=UA, timeout=60, **HTTP_KW)
            if r.status_code == 200 and "Symbol" in r.text[:200]:
                text = r.text
                break
        except Exception as e:
            log(f"symbol list {url} failed: {e}")
    if text is None:
        return None
    rows = []
    for line in text.splitlines()[1:]:
        v = line.split("|")
        if len(v) < 8 or v[5].strip() != "N" or v[7].strip() != "N":
            continue
        sym, name = v[1].strip(), v[2].strip()
        if not re.match(r"^[A-Z]+(\.[A-Z])?$", sym):   # drops preferreds ($) and odd symbols
            continue
        if NON_COMMON.search(name):                      # warrants, units, rights, notes, LP units
            continue
        rows.append({"ticker": sym, "yahoo": sym.replace(".", "-"), "name": name,
                     "exchange": EXCHANGES.get(v[3].strip(), v[3].strip() or "n/a")})
    return pd.DataFrame(rows).drop_duplicates("ticker")


# ─────────────────────────────────────────────────────────────────────────────
# Yahoo chart fetcher
# ─────────────────────────────────────────────────────────────────────────────

_tls = threading.local()
_pace_lock = threading.Lock()
_next_slot = [0.0]
_pause_until = [0.0]


def _session():
    if not hasattr(_tls, "s"):
        _tls.s = http.Session(**HTTP_KW) if HTTP_KW else http.Session()
        _tls.s.headers.update(UA)
    return _tls.s


def _pace():
    with _pace_lock:
        now = time.time()
        start = max(now, _next_slot[0], _pause_until[0])
        _next_slot[0] = start + 1.0 / MAX_REQ_PER_SEC
    time.sleep(max(0.0, start - time.time()))


def fetch_chart(symbol, rng="2y", tries=5):
    """Daily bars for one symbol. Returns (DataFrame, meta) or (None, reason)."""
    for attempt in range(tries):
        _pace()
        try:
            r = _session().get(CHART_URL.format(symbol), timeout=30,
                               params={"range": rng, "interval": "1d", "events": "div,splits",
                                       "includeAdjustedClose": "true"})
        except Exception as e:
            time.sleep(2 * (attempt + 1))
            reason = f"network: {e}"
            continue
        if r.status_code == 404:
            return None, "not found"
        if r.status_code == 429 or r.status_code >= 500:
            wait = 20 * (attempt + 1) + random.uniform(0, 5)
            with _pace_lock:
                _pause_until[0] = max(_pause_until[0], time.time() + wait)
            reason = f"http {r.status_code}"
            continue
        if r.status_code != 200:
            return None, f"http {r.status_code}"
        try:
            res = r.json()["chart"]["result"][0]
            return _parse_chart(res)
        except Exception as e:
            return None, f"parse: {e}"
    return None, reason


def _parse_chart(res):
    meta = res.get("meta", {})
    ts = res.get("timestamp")
    if not ts:
        return None, "no bars"
    q = res["indicators"]["quote"][0]
    adj = (res["indicators"].get("adjclose") or [{}])[0].get("adjclose")
    tz = ZoneInfo(meta.get("exchangeTimezoneName") or "America/New_York")
    dates = [dt.datetime.fromtimestamp(t, tz).date() for t in ts]
    df = pd.DataFrame({"open": q.get("open"), "high": q.get("high"), "low": q.get("low"),
                       "close": q.get("close"), "volume": q.get("volume"),
                       "adjclose": adj if adj else [None] * len(ts)},
                      index=pd.Index(dates, name="date"), dtype="float64")
    df = df[~df.index.duplicated(keep="last")]

    # Yahoo often leaves the latest daily close empty for hours after the bell while the
    # official close sits in meta.regularMarketPrice. Patch it when the meta time is that day.
    last = df.index[-1]
    rmt = meta.get("regularMarketTime")
    if pd.isna(df.at[last, "close"]) and meta.get("regularMarketPrice") and rmt:
        mdate = dt.datetime.fromtimestamp(rmt, tz).date()
        if mdate == last:
            df.at[last, "close"] = float(meta["regularMarketPrice"])
            for col, key in (("high", "regularMarketDayHigh"), ("low", "regularMarketDayLow")):
                if pd.isna(df.at[last, col]) and meta.get(key):
                    df.at[last, col] = float(meta[key])
    return df, meta


def fetch_many(symbols, rng="2y"):
    out, fails = {}, {}
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = {ex.submit(fetch_chart, s, rng): s for s in symbols}
        for i, f in enumerate(as_completed(futs), 1):
            s = futs[f]
            try:
                df, meta = f.result()
            except Exception as e:
                df, meta = None, str(e)
            if df is None:
                fails[s] = meta
            else:
                out[s] = (df, meta)
            if i % 500 == 0:
                log(f"  prices {i}/{len(symbols)} ({time.time() - t0:.0f}s, {len(fails)} failed)")
    return out, fails


def drop_unfinished_today(df):
    """Manual runs during market hours: drop today's partial bar."""
    now = dt.datetime.now(ET)
    if len(df) and df.index[-1] == now.date() and now.time() < dt.time(16, 10):
        return df.iloc[:-1]
    return df


def adjusted(df):
    """Split and dividend adjusted OHLC, like yfinance auto_adjust=True (volume left as is)."""
    df = df.dropna(subset=["close"])
    factor = (df["adjclose"] / df["close"]).replace([np.inf, -np.inf], np.nan)
    factor = factor.ffill().fillna(1.0)
    out = df.copy()
    out["high_raw"] = df["high"]   # split-adjusted only: matches Yahoo/TradingView 52-week high
    for c in ("open", "high", "low", "close"):
        out[c] = df[c] * factor
    return out


# ─────────────────────────────────────────────────────────────────────────────
# RS math (Fred6725 / skyte rs-log, kept identical)
# ─────────────────────────────────────────────────────────────────────────────

def _q_perf(c, n):
    length = min(len(c), n * int(252 / 4))
    if length < 2:
        raise ValueError
    return c[-1] / c[-length] - 1


def strength(c):
    try:
        return 0.4 * _q_perf(c, 1) + 0.2 * _q_perf(c, 2) + 0.2 * _q_perf(c, 3) + 0.2 * _q_perf(c, 4)
    except Exception:
        return 0


def relative_strength(c, ref):
    rs = (1 + strength(c)) / (1 + strength(ref)) * 100
    return int(rs * 100) / 100


def rs_set(c, ref):
    """RS now and 1m / 3m / 6m ago (20-bar months), exactly as Fred6725."""
    m = 20
    return (relative_strength(c, ref), relative_strength(c[:-m], ref[:-m]),
            relative_strength(c[:-3 * m], ref[:-3 * m]), relative_strength(c[:-6 * m], ref[:-6 * m]))


def pct_rank(series):
    return pd.qcut(series, 100, labels=False, duplicates="drop")


# ─────────────────────────────────────────────────────────────────────────────
# Ticker info cache
# ─────────────────────────────────────────────────────────────────────────────

def _num(x):
    try:
        x = float(x)
        return None if math.isnan(x) else x
    except (TypeError, ValueError):
        return None


def load_info():
    path = os.path.join(DATA_DIR, "ticker_info.csv")
    if os.path.exists(path):
        info = pd.read_csv(path, dtype={"ticker": str}, keep_default_na=False, na_values=[""])
        for c in INFO_COLUMNS:
            if c not in info:
                info[c] = None
        info = info.drop_duplicates("ticker", keep="last")
        return info[INFO_COLUMNS].set_index("ticker")
    log("No ticker_info.csv yet: seeding sector/industry/shares from Fred6725's public cache")
    rows = []
    try:
        r = http.get(FRED_INFO_URL, headers=UA, timeout=120, **HTTP_KW)
        r.raise_for_status()
        for t, v in r.json().items():
            i = (v or {}).get("info", {}) or {}
            rows.append({"ticker": t, "name": None, "sector": i.get("sector"),
                         "industry": i.get("industry"), "country": None, "quote_type": None,
                         # Fred stores fast_info 'shares' (shares outstanding) as floatShares
                         "shares": _num(i.get("floatShares")),
                         "float_shares": _num(i.get("floatShares")),
                         "short_pct_float": _num(i.get("shortPercentOfFloat")),
                         "revenue_growth": _num(i.get("revenueGrowth")),
                         "info_source": "fred_seed", "info_updated": "2000-01-01"})
        log(f"  seeded {len(rows)} tickers")
    except Exception as e:
        warn(f"could not seed ticker info from Fred6725 ({e}); sectors fill in over coming runs")
    info = pd.DataFrame(rows, columns=INFO_COLUMNS).drop_duplicates("ticker", keep="last")
    return info.set_index("ticker")


def refresh_info(info, universe, n):
    """Refresh the n most out-of-date tickers (never-fetched first) from Yahoo quoteSummary."""
    if n <= 0:
        return info, 0
    try:
        import yfinance as yf
    except ImportError:
        warn("yfinance not installed: ticker info not refreshed")
        return info, 0
    tick = universe.set_index("ticker")
    order = []
    for t in tick.index:
        upd = info.at[t, "info_updated"] if t in info.index else None
        order.append((0 if t not in info.index else 1, str(upd or "1900-01-01"), t))
    order.sort()
    todo = [t for _, _, t in order[:n]]
    done, fails_in_row = 0, 0
    today = dt.date.today().isoformat()
    for t in todo:
        try:
            d = yf.Ticker(tick.at[t, "yahoo"]).info or {}
        except Exception as e:
            d = {}
            if "Rate" in type(e).__name__ or "Too Many" in str(e):
                warn("Yahoo rate-limited the info refresh; stopped early")
                break
        if not d or ("quoteType" not in d and "sector" not in d):
            fails_in_row += 1
            if fails_in_row >= 15:
                warn("15 empty info replies in a row; info refresh stopped early")
                break
            continue
        fails_in_row = 0
        prev = info.loc[t].to_dict() if t in info.index else {}
        row = {
            "name": d.get("longName") or d.get("shortName") or prev.get("name"),
            "sector": d.get("sector") or prev.get("sector"),
            "industry": d.get("industry") or prev.get("industry"),
            "country": d.get("country") or prev.get("country"),
            "quote_type": d.get("quoteType") or prev.get("quote_type"),
            "shares": _num(d.get("sharesOutstanding")) or _num(d.get("impliedSharesOutstanding"))
            or prev.get("shares"),
            "float_shares": _num(d.get("floatShares")) or prev.get("float_shares"),
            "short_pct_float": _num(d.get("shortPercentOfFloat")),
            "revenue_growth": _num(d.get("revenueGrowth")),
            "info_source": "yahoo", "info_updated": today,
        }
        for k, v in row.items():
            info.loc[t, k] = v
        done += 1
        time.sleep(0.3 + random.uniform(0, 0.3))
    return info, done


# ─────────────────────────────────────────────────────────────────────────────
# Builders
# ─────────────────────────────────────────────────────────────────────────────

def build_rs(prices, ref_close, universe, info, session):
    """Per-ticker stats + RS ranking. Returns the full stats frame (one row per ranked ticker)."""
    uni = universe.set_index("ticker")
    sessions = ref_close.index
    cutoff = sessions[-6] if len(sessions) >= 6 else sessions[0]   # must have traded in last 5
    ref = ref_close.values
    rows, hist_rs = [], {k: {} for k in range(1, 6)}
    for t, df in prices.items():
        if df is None or len(df) < 6 * 20 or df.index[-1] < cutoff:
            continue
        sec = info.at[t, "sector"] if t in info.index else None
        ind = info.at[t, "industry"] if t in info.index else None
        sec = None if pd.isna(sec) or str(sec) in UNKNOWN else str(sec)
        ind = None if pd.isna(ind) or str(ind) in UNKNOWN else str(ind)
        qt = info.at[t, "quote_type"] if t in info.index else None
        if sec is None and ind is None:          # Fred's rule: drops funds and shells
            continue
        if isinstance(qt, str) and qt and qt not in ("EQUITY",):
            continue
        c = df["close"].values
        rs, rs1, rs3, rs6 = rs_set(c, ref)
        if rs >= 590:                             # Fred's outlier cap
            continue
        for k in range(1, 6):                     # RS k sessions ago, for the 5-day group change
            hist_rs[k][t] = relative_strength(c[:-k], ref[:-k])
        vol = df["volume"].values
        shares = _num(info.at[t, "shares"]) if t in info.index else None
        price = float(c[-1])
        hi = df["high_raw"].values[-252:]
        high52 = float(np.nanmax(hi)) if len(hi) else None
        rows.append({
            "Ticker": t, "Sector": sec or "n/a", "Industry": ind or "n/a",
            "Exchange": uni.at[t, "exchange"] if t in uni.index else "n/a",
            "Relative Strength": rs, "1M": rs1, "3M": rs3, "6M": rs6,
            "Price": round(price, 2),
            "MarketCap": shares * price if shares else None,
            "Float": _num(info.at[t, "float_shares"]) if t in info.index else None,
            "ShortFloatPct": _num(info.at[t, "short_pct_float"]) if t in info.index else None,
            "52WkHigh": round(high52, 2) if high52 else None,
            "PctFrom52WkHigh": round((price / high52 - 1) * 100, 2) if high52 else None,
            "AvgVol10": _avg(vol, 10), "AvgVol30": _avg(vol, 30), "AvgVol50": _avg(vol, 50),
            "RevenueGrowth": _num(info.at[t, "revenue_growth"]) if t in info.index else None,
            "Date": df.index[-1].isoformat(),
            "Name": (info.at[t, "name"] if t in info.index and not pd.isna(info.at[t, "name"])
                     else (uni.at[t, "name"] if t in uni.index else "")),
            "Country": info.at[t, "country"] if t in info.index else None,
            "VolToday": float(vol[-1]) if len(vol) and not np.isnan(vol[-1]) else None,
            "Pct1d": _ret(c, 1), "Pct5d": _ret(c, 5), "Pct21d": _ret(c, 21),
        })
    st = pd.DataFrame(rows)
    st["Percentile"] = pct_rank(st["Relative Strength"])
    st["1M_RS_Percentile"] = pct_rank(st["1M"])
    st["3M_RS_Percentile"] = pct_rank(st["3M"])
    st["6M_RS_Percentile"] = pct_rank(st["6M"])
    for k in range(1, 6):
        s = pd.Series(hist_rs[k])
        st[f"Pct_{k}ago"] = st["Ticker"].map(pct_rank(s))
    st = st.sort_values("Relative Strength", ascending=False).reset_index(drop=True)
    st["Rank"] = range(1, len(st) + 1)
    st["Liquid"] = ((st["MarketCap"].fillna(0) >= LIQ_MIN_MCAP) & (st["Price"] >= LIQ_MIN_PRICE)
                    & (st["AvgVol50"].fillna(0) * st["Price"] >= LIQ_MIN_DOLLAR_VOL)
                    & (st["AvgVol50"].fillna(0) >= LIQ_MIN_SHARES))
    return st


def _avg(v, n):
    x = v[-n:]
    x = x[~np.isnan(x)]
    return int(x.mean()) if len(x) else None


def _ret(c, n):
    return round((c[-1] / c[-1 - n] - 1) * 100, 2) if len(c) > n and c[-1 - n] else None


def vol_tag(row):
    av, v, p = row.get("AvgVol50"), row.get("VolToday"), row.get("Pct1d")
    if not av or v is None or p is None or pd.isna(v):
        return "n/c"
    rv = v / av
    if p > 0 and rv >= 1.5:
        return "Accumulation"
    if p < 0 and rv >= 1.5:
        return "Distribution"
    if rv < 0.7:
        return "Quiet"
    return "Normal"


def build_groups(st, session):
    """Group summary rows + member rows for baskets.csv."""
    st = st.copy()
    st["Leader"] = (st["Percentile"] >= 80) & (st["PctFrom52WkHigh"] >= -25)
    st["RS90w15"] = (st["Percentile"] >= 90) & (st["PctFrom52WkHigh"] >= -15)
    groups = []
    liq = st[st["Liquid"]]
    for ind, g in liq.groupby("Industry"):
        if ind == "n/a" or len(g) < GROUP_MIN_LIQUID:
            continue
        priced = g.nlargest(GROUP_MAX_MEMBERS, "MarketCap")
        groups.append(("industry", ind, g, priced))
    for name, members in BASKETS.items():
        g = st[st["Ticker"].isin(members) & st["Liquid"]]
        groups.append(("basket", name, g, g))
    summ, member_rows = [], []
    for kind, name, g, priced in groups:
        p1 = priced["Pct1d"].dropna()
        med_now = g["Percentile"].median() if len(g) else None
        med_5 = g["Pct_5ago"].median() if len(g) else None
        row = {
            "date": session, "group": name, "kind": kind, "n_liquid": len(g),
            "n_priced": int(p1.size),
            "median_rs": _r(med_now), "median_rs_5d_ago": _r(med_5),
            "rs_chg_5d": _r(med_now - med_5) if med_now is not None and med_5 is not None else None,
            "median_1m": _r(g["1M_RS_Percentile"].median()) if len(g) else None,
            "median_3m": _r(g["3M_RS_Percentile"].median()) if len(g) else None,
            "leaders": int(g["Leader"].sum()), "rs90_within15": int(g["RS90w15"].sum()),
            "mean_pct_1d": _r(p1.mean(), 2), "median_pct_1d": _r(p1.median(), 2),
            "up5": int((p1 >= 5).sum()), "down5": int((p1 <= -5).sum()),
            "mean_pct_5d": _r(priced["Pct5d"].mean(), 2),
            "median_off_high": _r(priced["PctFrom52WkHigh"].median(), 2),
            "top_names": ",".join(g.sort_values("Relative Strength", ascending=False)["Ticker"].head(5)),
        }
        flags = []
        if row["n_priced"]:
            if (row["mean_pct_1d"] is not None and row["mean_pct_1d"] <= -3) or row["down5"] >= 3 \
                    or (row["median_off_high"] is not None and row["median_off_high"] <= -15):
                flags.append("BREAKING DOWN")
            if (row["mean_pct_1d"] is not None and row["mean_pct_1d"] >= 3) or row["up5"] >= 3:
                flags.append("RIPPING")
        if row["rs_chg_5d"] is not None and row["rs_chg_5d"] <= -5:
            flags.append("FADING")
        row["health_flag"] = "; ".join(flags) or "ok"
        summ.append(row)
    gs = pd.DataFrame(summ)
    ind = gs[gs["kind"] == "industry"].sort_values("median_rs", ascending=False)
    gs["rank_median_rs"] = gs["group"].map({g: i for i, g in enumerate(ind["group"], 1)})
    keep = set(ind["group"].head(TOP_GROUPS)) | set(BASKETS)
    for kind, name, g, priced in groups:
        if name not in keep:
            continue
        mem = (st[st["Ticker"].isin(BASKETS[name])] if kind == "basket" else priced)
        for _, m in mem.iterrows():
            member_rows.append({
                "date": session, "group": name, "kind": kind, "ticker": m["Ticker"],
                "close": m["Price"], "pct_1d": m["Pct1d"], "pct_5d": m["Pct5d"],
                "pct_21d": m["Pct21d"], "pct_off_high": m["PctFrom52WkHigh"],
                "rs": m["Percentile"], "rs_1m": m["1M_RS_Percentile"],
                "rs_5d_ago": m["Pct_5ago"], "market_cap": m["MarketCap"],
                "avg_dollar_vol50": round(m["AvgVol50"] * m["Price"]) if m["AvgVol50"] else None,
                "liquid": "Y" if m["Liquid"] else "N", "vol_tag": vol_tag(m),
                "price_date": m["Date"],
            })
        if kind == "basket":
            for t in set(BASKETS[name]) - set(mem["Ticker"]):
                member_rows.append({"date": session, "group": name, "kind": kind, "ticker": t,
                                    "liquid": "n/c", "vol_tag": "n/c"})
    return gs.sort_values(["kind", "rank_median_rs", "group"]), pd.DataFrame(member_rows)


def _r(x, nd=1):
    return None if x is None or pd.isna(x) else round(float(x), nd)


def merge_history(path, new, keep_sessions, key_cols):
    if os.path.exists(path):
        old = pd.read_csv(path, dtype=str, keep_default_na=False)
        dates = set(new["date"].astype(str))
        old = old[~old["date"].isin(dates)]
        allr = pd.concat([old, new.astype(object)], ignore_index=True)
    else:
        allr = new
    allr["date"] = allr["date"].astype(str)
    keep = sorted(allr["date"].unique())[-keep_sessions:]
    allr = allr[allr["date"].isin(keep)]
    return allr.sort_values("date", kind="stable")   # keeps each day's row order


def build_index_file(session_hint):
    path = os.path.join(DATA_DIR, "index_volume.csv")
    old = pd.read_csv(path, dtype={"date": str}) if os.path.exists(path) else None
    got, fails = fetch_many(INDEX_SYMBOLS, rng="2y")
    for s, why in fails.items():
        warn(f"index symbol {s} not fetched: {why}")
    frames = []
    for s, (df, meta) in got.items():
        df = drop_unfinished_today(df).dropna(subset=["close"]).copy()
        df["symbol"] = s
        df["pct_change"] = (df["close"].pct_change() * 100).round(3)
        v = df["volume"].where(df["volume"] > 0)
        df["vol_vs_prev_pct"] = ((v / v.shift(1) - 1) * 100).round(2)
        med50 = v.rolling(50, min_periods=20).median().shift(1)
        df["vol_vs_med50_pct"] = ((v / med50 - 1) * 100).round(2)
        df["vol_status"] = np.where(v.isna(), "missing",
                                    np.where(v < 0.6 * med50, "low_check", "ok"))
        if s == "^VIX":   # Yahoo carries no volume for the VIX
            df["vol_status"] = "n/a"
        elif s == "^RUT":   # Yahoo copies the NYSE figure here: not the Russell's own volume
            df["vol_status"] = "unreliable"
        frames.append(df.reset_index())
    if not frames:
        warn("index_volume.csv not updated: no index data")
        return None
    new = pd.concat(frames, ignore_index=True)
    new["date"] = new["date"].astype(str)
    # ^GSPC and ^NYA carry the same NYSE composite volume on Yahoo once it settles.
    wide = new.pivot_table(index="date", columns="symbol", values="volume", aggfunc="last")
    if {"^NYA", "^GSPC"} <= set(wide.columns):
        diff = (wide["^NYA"] - wide["^GSPC"]).abs() > 0.01 * wide[["^NYA", "^GSPC"]].max(axis=1)
        bad = set(wide.index[diff])
        m = new["symbol"].isin(["^NYA", "^GSPC"]) & new["date"].isin(bad) & (new["vol_status"] == "ok")
        new.loc[m, "vol_status"] = "unsettled"
    # Keep a trail when Yahoo revises a volume we already published.
    new["prior_volume_seen"] = None
    if old is not None and "volume" in old:
        prev = old.set_index(["date", "symbol"])["volume"]
        for i, r in new.iterrows():
            k = (r["date"], r["symbol"])
            if k in prev.index and pd.notna(prev[k]) and pd.notna(r["volume"]) \
                    and abs(prev[k] - r["volume"]) > 0.01 * max(prev[k], 1):
                new.at[i, "prior_volume_seen"] = prev[k]
    new["fetched_utc"] = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
    if old is not None:
        old = old[~old.set_index(["date", "symbol"]).index.isin(
            new.set_index(["date", "symbol"]).index)]
        new = pd.concat([old, new], ignore_index=True)
    new = new.sort_values(["symbol", "date"]).groupby("symbol").tail(INDEX_SESSIONS)
    cols = ["date", "symbol", "open", "high", "low", "close", "volume", "pct_change",
            "vol_vs_prev_pct", "vol_vs_med50_pct", "vol_status", "prior_volume_seen", "fetched_utc"]
    new = new[cols].sort_values(["date", "symbol"])
    new.loc[new["symbol"] == "^RUT", "vol_status"] = "unreliable"   # also fixes rows saved earlier
    for c in ("open", "high", "low", "close"):
        new[c] = new[c].round(4)
    new.to_csv(path, index=False)
    status = {}
    for s in INDEX_SYMBOLS:
        r = new[new["symbol"] == s].tail(1)
        if len(r):
            r = r.iloc[0]
            status[s] = {"date": r["date"], "close": r["close"],
                         "volume": None if pd.isna(r["volume"]) else int(r["volume"]),
                         "vol_status": r["vol_status"]}
    return status


def _fetched_et_date(x):
    try:
        return dt.datetime.strptime(str(x), "%Y-%m-%dT%H:%MZ").replace(
            tzinfo=dt.timezone.utc).astimezone(ET).date().isoformat()
    except (ValueError, TypeError):
        return None


def build_dd_file():
    """distribution_days.csv: one row per index per session, judged by Mr L's rule (close down
    more than 0.2% on higher volume than the prior session). S&P 500: ^GSPC % change with NYSE
    Composite volume (^NYA, or ^GSPC's copy while ^NYA is blank), SPY volume as a cross-check.
    Nasdaq: ^IXIC % change and volume. Rebuilt from index_volume.csv every run."""
    src = os.path.join(DATA_DIR, "index_volume.csv")
    if not os.path.exists(src):
        warn("distribution_days.csv not built: no index_volume.csv")
        return None
    iv = pd.read_csv(src, dtype={"date": str})
    tab = {s: g.set_index("date") for s, g in iv.groupby("symbol")}

    def vol_on(sym, d):
        t = tab.get(sym)
        if t is None or d not in t.index or pd.isna(t.at[d, "volume"]) or t.at[d, "volume"] <= 0:
            return None
        return float(t.at[d, "volume"])

    def volume(name, d):
        """(volume, status, label) for one session; status final / provisional / unsettled /
        missing."""
        if name == "S&P 500":
            nya, gspc = vol_on("^NYA", d), vol_on("^GSPC", d)
            v, lab = (nya, "^NYA") if nya else (gspc, "^GSPC")
            if v is None:
                return None, "missing", lab
            fetched = _fetched_et_date(tab["^GSPC"].at[d, "fetched_utc"]) if "^GSPC" in tab \
                and d in tab["^GSPC"].index else None
            if fetched is not None and fetched <= d:
                return v, "provisional", lab
            if not (nya and gspc) or abs(nya - gspc) > 0.01 * max(nya, gspc):
                return v, "unsettled", lab        # ^NYA blank or the two disagree
            return v, "final", lab
        v = vol_on("^IXIC", d)
        if v is None:
            return None, "missing", "^IXIC"
        fetched = _fetched_et_date(tab["^IXIC"].at[d, "fetched_utc"])
        return v, ("provisional" if fetched is not None and fetched <= d else "final"), "^IXIC"

    rows, summary = [], {}
    for name, isym in (("S&P 500", "^GSPC"), ("Nasdaq Composite", "^IXIC")):
        if isym not in tab:
            continue
        ix = tab[isym].sort_index()
        dates = list(ix.index)
        for i in range(1, len(dates)):
            d, p = dates[i], dates[i - 1]
            pct = (ix.at[d, "close"] / ix.at[p, "close"] - 1) * 100
            v, vs, lab = volume(name, d)
            pv, pvs, _ = volume(name, p)
            note = ""
            if pct >= DD_DROP_PCT:
                verdict = "no"
            elif v is None or pv is None:
                verdict, note = "pending", "volume missing"
            elif vs == "final" and pvs == "final":
                verdict = "DD" if v > pv else "no"
            elif v > pv and pvs == "final":
                # Late revisions have only added volume so far: already higher stays higher.
                verdict, note = "DD", "provisional volume already above the prior session"
            else:
                verdict, note = "pending", f"volume {vs if vs != 'final' else pvs}: recheck next run"
            row = {"date": d, "index": name, "index_symbol": isym,
                   "close": round(float(ix.at[d, "close"]), 4), "pct_change": round(pct, 3),
                   "vol_symbol": lab, "volume": int(v) if v else None,
                   "prior_volume": int(pv) if pv else None,
                   "vol_vs_prev_pct": round((v / pv - 1) * 100, 2) if v and pv else None,
                   "vol_status": vs, "dd": verdict, "note": note,
                   "spy_volume": None, "spy_vol_vs_prev_pct": None, "spy_hint": None,
                   "volume_split": None}
            if name == "S&P 500":
                sv, spv = vol_on("SPY", d), vol_on("SPY", p)
                if sv and spv:
                    row["spy_volume"] = int(sv)
                    row["spy_vol_vs_prev_pct"] = round((sv / spv - 1) * 100, 2)
                    if pct < DD_DROP_PCT:
                        row["spy_hint"] = "DD" if sv > spv else "no"
                        if verdict in ("DD", "no") and row["spy_hint"] != verdict:
                            row["volume_split"] = "Y"
            rows.append(row)
        last = [r for r in rows if r["index"] == name][-25:]
        if last:
            summary[name] = {
                "last_date": last[-1]["date"], "today": last[-1]["dd"],
                "pct_change": last[-1]["pct_change"], "vol_symbol": last[-1]["vol_symbol"],
                "vol_status": last[-1]["vol_status"], "vol_vs_prev_pct": last[-1]["vol_vs_prev_pct"],
                "dd_last25_raw": sum(r["dd"] == "DD" for r in last),
                "pending_last25": sum(r["dd"] == "pending" for r in last),
                "note": "raw count: no 5% rally expiry applied",
            }
    pd.DataFrame(rows).sort_values(["date", "index"]).to_csv(
        os.path.join(DATA_DIR, "distribution_days.csv"), index=False)
    return summary


# ─────────────────────────────────────────────────────────────────────────────
# Main
# ─────────────────────────────────────────────────────────────────────────────

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--info-refresh", type=int, default=INFO_REFRESH_PER_RUN)
    ap.add_argument("--limit", type=int, default=0, help="test on the first N tickers only")
    ap.add_argument("--out", default=DATA_DIR)
    ap.add_argument("--asof", default=None, help="testing: rank as of an earlier session YYYY-MM-DD")
    args = ap.parse_args()
    globals()["DATA_DIR"] = args.out
    os.makedirs(DATA_DIR, exist_ok=True)
    started = time.time()
    meta = {"generated_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "source": "Yahoo Finance chart endpoint (free); symbols from Nasdaq Trader",
            "rs_method": "Fred6725/skyte: 0.4*3m + 0.2*6m + 0.2*9m + 0.2*12m vs SPY, "
                         "percentile = qcut 100 (0 to 99)"}
    failed_stage = False

    # 1. Index file first: small, and the thing the FTD/DD trackers need most.
    try:
        log("Index OHLCV")
        meta["index_volume"] = build_index_file(None)
    except Exception as e:
        failed_stage = True
        warn(f"index_volume stage failed: {e}")
    meta["volume_rules"] = {
        "sp500_dd_volume": "NYSE Composite (^NYA; ^GSPC copy while ^NYA is blank)",
        "nasdaq_dd_volume": "^IXIC",
        "cross_check_only": "SPY volume (spy_hint column)",
        "unreliable_volume": ["^RUT"],
        "dd_rule": "close down more than 0.2% on volume higher than the prior session",
        "final_volume": "fetched on a later ET date than the session (next-morning run)",
    }
    try:
        meta["distribution_days"] = build_dd_file()
    except Exception as e:
        failed_stage = True
        warn(f"distribution_days stage failed: {e}")

    # 2. Universe and prices
    try:
        universe = load_universe()
        if universe is None or len(universe) < 3000:
            raise RuntimeError("symbol list unavailable or too short")
        if args.limit:
            extra = {t for m in BASKETS.values() for t in m}
            universe = pd.concat([universe.head(args.limit),
                                  universe[universe["ticker"].isin(extra)]]).drop_duplicates("ticker")
        log(f"Universe: {len(universe)} symbols")
        info = load_info()
        info, refreshed = refresh_info(info, universe, args.info_refresh)
        log(f"Ticker info refreshed this run: {refreshed}")
        info.reset_index().rename(columns={"index": "ticker"})[INFO_COLUMNS] \
            .sort_values("ticker").to_csv(os.path.join(DATA_DIR, "ticker_info.csv"), index=False)
        meta["ticker_info"] = {"rows": int(len(info)), "refreshed_this_run": refreshed,
                               "never_refreshed_from_yahoo": int((info["info_source"] != "yahoo").sum())}

        ymap = dict(zip(universe["yahoo"], universe["ticker"]))
        log("Prices (2y daily)")
        got, fails = fetch_many([REFERENCE] + list(ymap), rng="2y")
        if REFERENCE not in got:
            raise RuntimeError(f"benchmark {REFERENCE} not fetched: {fails.get(REFERENCE)}")
        asof = dt.date.fromisoformat(args.asof) if args.asof else None
        cut = (lambda d: d[d.index <= asof]) if asof else (lambda d: d)
        ref_df = cut(adjusted(drop_unfinished_today(got.pop(REFERENCE)[0])))
        session = ref_df.index[-1]
        meta["session_date"] = session.isoformat()
        log(f"Session date: {session}")
        prices = {}
        for y, (df, m) in got.items():
            if y not in ymap:
                continue
            itype = (m or {}).get("instrumentType")
            if itype and itype not in ("EQUITY",):
                continue
            prices[ymap[y]] = cut(adjusted(drop_unfinished_today(df)))
        priced_today = sum(1 for d in prices.values() if len(d) and d.index[-1] == session)
        coverage = priced_today / max(1, len(universe))
        meta.update({"universe": int(len(universe)), "fetched": len(prices),
                     "fetch_failed": len(fails), "priced_on_session": priced_today,
                     "coverage_pct": round(coverage * 100, 1)})
        log(f"Priced on {session}: {priced_today}/{len(universe)} ({coverage:.0%})")

        if coverage < 0.5 and not args.limit:
            raise RuntimeError(f"only {coverage:.0%} of the universe priced; RS file left unchanged")
        if coverage < 0.85 and not args.limit:
            warn(f"price coverage only {coverage:.0%}; RS ranks are approximate today")

        # 3. RS file
        st = build_rs(prices, ref_df["close"], universe, info, session.isoformat())
        out = st[RS_COLUMNS]
        out.to_csv(os.path.join(DATA_DIR, "rs_stocks.csv"), index=False)
        meta["rs_rows"] = int(len(out))
        meta["rs_rows_on_session"] = int((out["Date"] == session.isoformat()).sum())
        log(f"rs_stocks.csv: {len(out)} rows")

        # 4. Groups and baskets
        gs, members = build_groups(st, session.isoformat())
        merge_history(os.path.join(DATA_DIR, "groups.csv"), gs, HISTORY_SESSIONS,
                      ["kind", "group"]).to_csv(os.path.join(DATA_DIR, "groups.csv"), index=False)
        merge_history(os.path.join(DATA_DIR, "baskets.csv"), members, HISTORY_SESSIONS,
                      ["group", "ticker"]).to_csv(os.path.join(DATA_DIR, "baskets.csv"), index=False)
        flagged = gs[gs["health_flag"] != "ok"]
        meta["groups"] = {"ranked_industries": int((gs["kind"] == "industry").sum()),
                          "baskets": len(BASKETS),
                          "flags": {r["group"]: r["health_flag"] for _, r in flagged.iterrows()
                                    if r["kind"] == "basket" or (r["rank_median_rs"] or 99) <= 15}}
        missing = sorted({t for m in BASKETS.values() for t in m} - set(st["Ticker"]))
        if missing:
            NOTES.append(f"basket tickers not in the RS file (delisted, renamed or no data): "
                         f"{', '.join(missing)}")
    except Exception as e:
        failed_stage = True
        warn(f"RS / groups stage failed: {e}")

    meta["warnings"] = WARNINGS
    meta["notes"] = NOTES
    meta["status"] = "ok" if not failed_stage and not WARNINGS else ("degraded" if not failed_stage else "failed")
    meta["runtime_s"] = int(time.time() - started)
    with open(os.path.join(DATA_DIR, "meta.json"), "w") as f:
        json.dump(meta, f, indent=2, default=str)
    log(f"Done in {meta['runtime_s']}s, status {meta['status']}")
    return 1 if failed_stage else 0


if __name__ == "__main__":
    sys.exit(main())
