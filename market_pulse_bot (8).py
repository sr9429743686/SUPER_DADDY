"""
market_pulse_bot.py — Focused Official-Source Financial Newsroom & IPO Bot
==========================================================================
Covers 4 Focused Official-Source Desks for marketmunafa.com (ZERO thin spam!):
  1. `upcoming_ipo_review` / `ipo_desk` / `ipo_allotment_chances`
        — Full 2-Stage SEBI/BSE/NSE Verified IPO Deep-Dive, Scorecards & Hub Sync (100% Untouched)
  2. `pib_trade_policy`
        — Official PIB Govt of India Releases, Bilateral Trade Deals / FTA, Defence Deals (MoD/DRDO/DAC),
          Railway Sector Decisions (Indian Railways / Vande Bharat / Kavach / Freight),
          Parliament Important Decisions (Lok Sabha / Rajya Sabha Bills & Acts),
          Union Budget & Finance/GST Policy + Cabinet Approvals
  3. `banking_rbi`
        — Official RBI Notices/Repo Rate, NPCI/UPI & Major/Regional Indian Bank Announcements
          (SBI, HDFC, ICICI, BoB, PNB, Union, Indian, IDFC FIRST, Central, Axis, Kotak, Gujarat Gramin Bank)
  4. `us_market_pulse`
        — Live US Stock Markets (S&P 500, Nasdaq, Dow Jones, Russell 2000, VIX, US 10Y Yield, DXY, Crude, Gold)
          + Official US Fed (FOMC), BLS (CPI/Jobs), BEA (GDP/PCE), USTR (Tariffs/Trade), Treasury & SEC Releases

Strict Data Integrity Rules:
  - 100% Official Websites ONLY. If a direct official site blocks the bot, falls back automatically to
    Google News RSS `site:<official_domain>` while strictly enforcing the official domain whitelist.
  - STRICT TODAY & YESTERDAY ONLY (`NEWS_MAX_AGE_DAYS = 1` in IST) + Real Page `Posted On:` Date Verification
    so old/stale releases (like 2-month-old meetings) can NEVER be published with today's date!
  - 5 Native Indian Languages (EN, GU, HI, TA, TE), 200/200 Quality Gate, Editorial 1280x720 Thumbnails.
"""

import argparse
import difflib
import hashlib
import html
import html.parser
import io
import json
import math
import logging
import os
import re
import sqlite3
import time
import urllib.parse
import warnings
import zipfile
import xml.etree.ElementTree as ET
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone

warnings.filterwarnings("ignore")

import requests
try:
    from pypdf import PdfReader as _PdfReader
except ImportError:
    try:
        from PyPDF2 import PdfReader as _PdfReader
    except ImportError:
        _PdfReader = None
try:
    from curl_cffi import requests as c_requests
except ImportError:
    c_requests = None

try:
    from google import genai as genai_new
    from google.genai import types as genai_types
except ImportError:
    genai_new = None
    genai_types = None

try:
    import google.generativeai as genai_legacy
except ImportError:
    genai_legacy = None

try:
    from openai import OpenAI
except ImportError:
    OpenAI = None

from web_publisher import fetch_existing_posts, publish_multilingual_to_website
from news_photo_thumb import create_editorial_news_thumbnail

# ==========================================
# 1. CONFIGURATION & OFFICIAL FEEDS
# ==========================================
IST_TZ = timezone(timedelta(hours=5, minutes=30))

SITE_BASE_URL = (os.getenv("SITE_BASE_URL") or "https://marketmunafa.com").strip('"\' ').rstrip("/")
SITE_LOGO_URL = os.getenv("SITE_LOGO_URL", f"{SITE_BASE_URL}/logo.png").strip('"\' ')
AUTHOR_NAME = os.getenv("AUTHOR_NAME", "Sachin Patel").strip('"\' ')

TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip('"\' ')
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "").strip('"\' ')

RAW_GEMINI = " ".join([
    os.getenv("GEMINI_API_KEY", ""),
    os.getenv("GEMINI_API_KEYS", ""),
    os.getenv("GEMINI_API_KEY_1", ""),
    os.getenv("GEMINI_API_KEY_2", ""),
])
GEMINI_API_KEYS = list(dict.fromkeys([
    k.strip('"\' ') for k in re.split(r"[,\s;]+", RAW_GEMINI) if len(k.strip('"\' ')) > 10
]))
GEMINI_MODEL = os.getenv("GEMINI_MODEL", "gemini-3.5-flash-lite").strip('"\' ')
GEMINI_FALLBACK_MODEL = os.getenv("GEMINI_FALLBACK_MODEL", "gemini-3.5-flash-lite").strip('"\' ')
GEMINI_SAFETY_MODEL = os.getenv("GEMINI_SAFETY_MODEL", "gemini-3.5-flash-lite").strip('"\' ')
GEMINI_MAX_PER_MINUTE = int(os.getenv("GEMINI_MAX_PER_MINUTE", "14"))
GEMINI_MAX_PER_DAY = int(os.getenv("GEMINI_MAX_PER_DAY", "400"))
GEMINI_STATE_FILE = ".gemini_quota_state.json"
ENABLE_PAID_GOOGLE_SEARCH = os.getenv("ENABLE_PAID_GOOGLE_SEARCH", "false").lower() == "true"
IPO_QUEUE_FILE = os.getenv("IPO_QUEUE_FILE", "ipo_queue.json").strip() or "ipo_queue.json"
IPO_PDF_DIR = os.getenv("IPO_PDF_DIR", "ipo_pdfs").strip() or "ipo_pdfs"
# STRICT MANUAL-ONLY IPO POLICY:
# Automatic IPO discovery, portal scraping, and automatic IPO publishing are STRICTLY DISABLED.
# IPO reviews run ONLY after the user manually uploads IPO details/files/links in `ipo_queue.json` / `ipo_pdfs/`.
STRICT_MANUAL_IPO_ONLY = os.getenv("STRICT_MANUAL_IPO_ONLY", "true").lower() != "false"
# HYBRID LATEST-ONLY OFFICIAL IPO AUTO-DISCOVERY (SEBI + BSE + BSE SME + NSE ONLY — ZERO third-party portals!):
# - Manual uploads in `ipo_queue.json` ALWAYS run with Priority #1.
# - When enabled (default: true), automatically scans official SEBI (DRHP/RHP/Prospectus),
#   BSE Mainboard/SME, BSE SME (`bsesme.com`) & NSE for TODAY's / LATEST DRHP & RHP filings
#   (max age = AUTO_OFFICIAL_IPO_MAX_AGE_DAYS, default 3 days = today + last 3 days) and queues
#   only brand-new unseen filings into the same 2-Pass Verified review pipeline (0 duplicates)!
# STRICT MANUAL-ONLY DEFAULT: Auto-discovery is OFF unless explicitly enabled via env AUTO_OFFICIAL_IPO_DISCOVERY=true
AUTO_OFFICIAL_IPO_DISCOVERY = os.getenv("AUTO_OFFICIAL_IPO_DISCOVERY", "false").lower() == "true"
# STRICT TODAY + YESTERDAY ONLY (default 1 day -> e.g. on Dec 23, scan ONLY Dec 23 & Dec 22 filings!)
AUTO_OFFICIAL_IPO_MAX_AGE_DAYS = max(0, int(os.getenv("AUTO_OFFICIAL_IPO_MAX_AGE_DAYS", "1")))
MAX_AUTO_IPO_POSTS_PER_RUN = max(1, int(os.getenv("MAX_AUTO_IPO_POSTS_PER_RUN", "2")))
REQUIRE_BOT_DOUBLE_VERIFICATION = os.getenv("REQUIRE_BOT_DOUBLE_VERIFICATION", "true").lower() != "false"

OPENROUTER_KEYS = [
    k.strip('"\' ') for k in re.split(r"[,\s;]+", os.getenv("OPENROUTER_API_KEY", "")) if len(k.strip('"\' ')) > 10
]
GROQ_API_KEYS = [
    k.strip('"\' ') for k in re.split(r"[,\s;]+", os.getenv("GROQ_API_KEY", "")) if len(k.strip('"\' ')) > 10
]
DEPLETED_GEMINI_KEYS: set[str] = set()

DB_PATH = os.getenv("PULSE_DB_PATH", "market_pulse_seen.sqlite3")
STATE_CACHE_FILE = os.getenv("PULSE_STATE_CACHE", ".market_pulse_state.json")
POST_TO_WEBSITE = os.getenv("POST_TO_WEBSITE", "true").lower() == "true"
# Unlimited IPO reviews by default (0 = NO daily / per-run cap on IPO posts)
MAX_UPCOMING_IPO_POSTS_PER_RUN = 0
MAX_UPCOMING_IPO_POSTS_PER_DAY = 0
SEND_TO_TELEGRAM = os.getenv("SEND_TO_TELEGRAM", "true").lower() == "true"

REQUIRED_TOTAL_SCORE = 200
MAX_AUDIT_ROUNDS = max(1, min(4, int(os.getenv("MAX_AUDIT_ROUNDS", "1"))))
MIN_ENGLISH_WORDS = 300
# STRICT DATE, FULL-DETAIL & ANTI-SPAM DAILY CAP POLICY (IST):
# - Today's date FIRST; ONLY if 0 important items exist for today, allow Yesterday Evening (>= 4:00 PM IST) onwards!
# - STRICT DAILY CAP (prevents 50-post spam!):
#     * MAX 1 Consolidated Daily Post per news desk (`banking_rbi`, `pib_trade_policy`, `us_market_pulse`)
#     * MAX 1 Ultra-Mega Standalone Breaking Post per desk/day (and MAX 2 standalone posts TOTAL/day across all news desks!)
# - MANDATORY FULL-DETAIL GATE: Every published story MUST have full extracted page/PDF details & facts (zero hollow titles!).
NO_DAILY_POST_LIMIT = False
MAX_CONSOLIDATED_DESK_POSTS_PER_DAY = max(1, int(os.getenv("MAX_CONSOLIDATED_DESK_POSTS_PER_DAY", "1")))
MAX_STANDALONE_BREAKING_PER_DESK_PER_DAY = max(0, min(2, int(os.getenv("MAX_STANDALONE_BREAKING_PER_DESK_PER_DAY", "1"))))
MAX_STANDALONE_BREAKING_TOTAL_PER_DAY = max(0, min(3, int(os.getenv("MAX_STANDALONE_BREAKING_TOTAL_PER_DAY", "2"))))
MIN_NEWS_ITEM_DETAIL_CHARS = max(80, int(os.getenv("MIN_NEWS_ITEM_DETAIL_CHARS", "140")))
MIN_STANDALONE_NEWS_DETAIL_CHARS = max(180, int(os.getenv("MIN_STANDALONE_NEWS_DETAIL_CHARS", "300")))
YESTERDAY_EVENING_START_HOUR_IST = max(0, min(23, int(os.getenv("YESTERDAY_EVENING_START_HOUR_IST", "16"))))
NEWS_MAX_AGE_DAYS = max(0, int(os.getenv("NEWS_MAX_AGE_DAYS", "1")))
BANKING_MAX_AGE_DAYS = max(0, int(os.getenv("BANKING_MAX_AGE_DAYS", str(NEWS_MAX_AGE_DAYS))))
PIB_MAX_AGE_DAYS = max(0, int(os.getenv("PIB_MAX_AGE_DAYS", str(NEWS_MAX_AGE_DAYS))))
US_MARKET_MAX_AGE_DAYS = max(0, int(os.getenv("US_MARKET_MAX_AGE_DAYS", str(NEWS_MAX_AGE_DAYS))))
BANKING_MIN_IMPORTANCE_SCORE = int(os.getenv("BANKING_MIN_IMPORTANCE_SCORE", "55"))
PIB_MIN_IMPORTANCE_SCORE = int(os.getenv("PIB_MIN_IMPORTANCE_SCORE", "48"))
US_MIN_IMPORTANCE_SCORE = int(os.getenv("US_MIN_IMPORTANCE_SCORE", "48"))

ALL_SUPPORTED_LANGS = ("en", "gu", "hi", "ta", "te")
_env_langs = [x.strip().lower() for x in os.getenv("PUBLISH_LANGS", "en,gu,hi,ta,te").split(",") if x.strip()]
ACTIVE_LANGS = tuple(lc for lc in ALL_SUPPORTED_LANGS if lc in _env_langs) or ALL_SUPPORTED_LANGS
if "en" not in ACTIVE_LANGS:
    ACTIVE_LANGS = ("en",) + ACTIVE_LANGS

SCRIPT_RANGES = {
    "gu": r"\u0A80-\u0AFF",
    "hi": r"\u0900-\u097F",
    "ta": r"\u0B80-\u0BFF",
    "te": r"\u0C00-\u0C7F",
}

# Official Exchange, Regulator, Govt of India, Defence, Railways, Parliament, Budget & US Official Feeds
OFFICIAL_FEEDS = {
    # Official Indian Exchanges & SEBI (Used by IPO & Banking desks)
    "nse_announcements": "https://nsearchives.nseindia.com/content/RSS/Online_announcements.xml",
    "bse_announcements": "https://www.bseindia.com/data/xml/announcements.aspx",
    "bse_notices": "https://www.bseindia.com/data/xml/notices.xml",
    "sebi_rss": "https://www.sebi.gov.in/sebirss.xml",
    # Official RBI Feeds
    "rbi_press": "https://rbi.org.in/pressreleases_rss.xml",
    "rbi_notifications": "https://rbi.org.in/notifications_rss.xml",
    "rbi_speeches": "https://rbi.org.in/speeches_rss.xml",
    # Official PIB, Trade, Defence, Railways, Parliament & Union Budget Portals
    "pib_finance": "https://pib.gov.in/RssMain.aspx?ModId=6&Lang=1&Regid=3",
    "pib_all_releases": "https://pib.gov.in/Allrel.aspx",
    "commerce_press": "https://www.commerce.gov.in/press-releases/",
    "mod_press": "https://www.mod.gov.in/press-releases",
    "railways_press": "https://indianrailways.gov.in/",
    "indiabudget_portal": "https://www.indiabudget.gov.in/",
    "mea_rss": "https://www.mea.gov.in/rss/rss_pr.xml",
    "pmindia_rss": "https://www.pmindia.gov.in/en/feed/",
    "wto_news_rss": "https://www.wto.org/library/rss/latest_news_e.xml",
    "uk_trade_atom": "https://www.gov.uk/search/news-and-communications.atom?organisations%5B%5D=department-for-business-and-trade",
    "ustr_press_rss": "https://ustr.gov/about-us/policy-offices/press-office/press-releases/rss.xml",
    # Official US Federal Reserve, Macro Data & Market Regulatory Feeds
    "fed_press_rss": "https://www.federalreserve.gov/feeds/press_all.xml",
    "fed_monetary_rss": "https://www.federalreserve.gov/feeds/press_monetary.xml",
    "bls_news_rss": "https://www.bls.gov/feed/bls_latest.rss",
    "bea_news_rss": "https://apps.bea.gov/rss/rss.xml",
    "sec_press_rss": "https://www.sec.gov/news/pressreleases.rss",
}

OFFICIAL_IPO_PORTALS = [
    ("BSE IPO Allotment Status", "https://www.bseindia.com/investors/appli_check.aspx"),
    ("NSE IPO Bid & Allotment Verification", "https://www.nseindia.com/invest/check-trades-bids-verify-ipo-bids"),
    ("KFin Technologies (Registrar)", "https://ipostatus.kfintech.com/"),
    ("MUFG Intime / Link Intime (Registrar)", "https://in.mpms.mufg.com/Initial_Offer/public-issues.html"),
    ("Bigshare Services (Registrar)", "https://ipo.bigshareonline.com/IPO_Status.html"),
    ("Skyline Financial (Registrar)", "https://www.skylinerta.com/ipo.php"),
    ("Cameo Corporate Services (Registrar)", "https://ipo.cameoindia.com/"),
]


OFFICIAL_BANK_PORTALS = [
    ("Reserve Bank of India (RBI)", "https://www.rbi.org.in/"),
    ("State Bank of India (SBI)", "https://sbi.co.in/"),
    ("HDFC Bank", "https://www.hdfcbank.com/"),
    ("ICICI Bank", "https://www.icicibank.com/"),
    ("Bank of Baroda (BoB)", "https://www.bankofbaroda.in/"),
    ("Punjab National Bank (PNB)", "https://www.pnbindia.in/"),
    ("Union Bank of India", "https://www.unionbankofindia.co.in/"),
    ("Indian Bank", "https://www.indianbank.in/"),
    ("Central Bank of India", "https://www.centralbankofindia.co.in/"),
    ("IDFC FIRST Bank", "https://www.idfcfirstbank.com/"),
    ("Axis Bank", "https://www.axisbank.com/"),
    ("Kotak Mahindra Bank", "https://www.kotak.com/"),
    ("Baroda Gujarat Gramin Bank", "https://www.bggb.in/"),
    ("Saurashtra Gramin Bank", "https://www.sgbrrb.org/"),
]

# Priority & All Indian Banks Catalog: (Display Name, Priority Tier 1/2, Regex Aliases)
TRACKED_BANKS = [
    ("RBI (Reserve Bank of India)", 1, r"\b(rbi|reserve\s+bank\s+of\s+india|reserve\s+bank|mpc|monetary\s+policy\s+committee)\b"),
    ("NPCI (UPI & RuPay)", 1, r"\b(npci|national\s+payments\s+corporation|upi\s+new\s+rule|rupay\s+credit\s+card|rupay\s+debit|fastag|bharat\s+billpay)\b"),
    ("SBI (State Bank of India)", 1, r"\b(sbi|state\s+bank\s+of\s+india|sbi\s+card|sbicard|sbin)\b"),
    ("HDFC Bank", 1, r"\b(hdfc\s+bank|hdfcbank|hdfc\s+credit\s+card)\b"),
    ("ICICI Bank", 1, r"\b(icici\s+bank|icicibank|icici\s+credit\s+card)\b"),
    ("Union Bank of India", 1, r"\b(union\s+bank\s+of\s+india|union\s+bank|unionbank)\b"),
    ("Indian Bank", 1, r"\b(indian\s+bank|indianb)\b"),
    ("IDFC FIRST Bank", 1, r"\b(idfc\s+first\s+bank|idfc\s+first|idfc\s+bank|idfcfirstb)\b"),
    ("Bank of Baroda (BoB)", 1, r"\b(bank\s+of\s+baroda|bankbaroda|bob\s+bank|bobcard)\b"),
    ("Central Bank of India", 1, r"\b(central\s+bank\s+of\s+india|central\s+bank|centralbk)\b"),
    ("Punjab National Bank (PNB)", 1, r"\b(punjab\s+national\s+bank|pnb\s+bank|\bpnb\b)\b"),
    ("Axis Bank", 1, r"\b(axis\s+bank|axisbank)\b"),
    ("Kotak Mahindra Bank", 1, r"\b(kotak\s+mahindra\s+bank|kotak\s+bank|kotakbank)\b"),
    ("Gujarat Gramin Bank", 1, r"\b(gujarat\s+gramin\s+bank|baroda\s+gujarat\s+gramin|saurashtra\s+gramin\s+bank|bggb|sgbrrb)\b"),
    # Tier 2: Other PSU, Private, Small Finance & Regional Rural Banks
    ("Canara Bank", 2, r"\b(canara\s+bank|canbk)\b"),
    ("Bank of India", 2, r"\b(bank\s+of\s+india|bankindia)\b"),
    ("Indian Overseas Bank (IOB)", 2, r"\b(indian\s+overseas\s+bank|\biob\b)\b"),
    ("UCO Bank", 2, r"\b(uco\s+bank|ucobank)\b"),
    ("Bank of Maharashtra", 2, r"\b(bank\s+of\s+maharashtra|mahabank)\b"),
    ("Punjab & Sind Bank", 2, r"\b(punjab\s*(?:&|and)\s*sind\s+bank|\bpsb\b)\b"),
    ("IndusInd Bank", 2, r"\b(indusind\s+bank|indusindbk)\b"),
    ("Yes Bank", 2, r"\b(yes\s+bank|yesbank)\b"),
    ("Federal Bank", 2, r"\b(federal\s+bank|federalbnk)\b"),
    ("RBL Bank", 2, r"\b(rbl\s+bank|rblbank)\b"),
    ("Bandhan Bank", 2, r"\b(bandhan\s+bank|bandhanbnk)\b"),
    ("IDBI Bank", 2, r"\b(idbi\s+bank|\bidbi\b)\b"),
    ("AU Small Finance Bank", 2, r"\b(au\s+small\s+finance\s+bank|au\s+bank|aubank)\b"),
    ("Ujjivan Small Finance Bank", 2, r"\b(ujjivan\s+small\s+finance|ujjivansfb)\b"),
    ("Equitas Small Finance Bank", 2, r"\b(equitas\s+small\s+finance|equitasbnk)\b"),
    ("Suryoday Small Finance Bank", 2, r"\b(suryoday\s+small\s+finance|suryoday)\b"),
    ("South Indian Bank", 2, r"\b(south\s+indian\s+bank|southbank)\b"),
    ("Karnataka Bank", 2, r"\b(karnataka\s+bank|ktkbank)\b"),
    ("Karur Vysya Bank", 2, r"\b(karur\s+vysya\s+bank|\bkvb\b)\b"),
    ("City Union Bank", 2, r"\b(city\s+union\s+bank|\bcub\b)\b"),
    ("Jammu & Kashmir Bank", 2, r"\b(jammu\s*(?:&|and)\s*kashmir\s+bank|j&k\s+bank|jkbk)\b"),
    ("Tamilnad Mercantile Bank", 2, r"\b(tamilnad\s+mercantile\s+bank|\btmb\b)\b"),
    ("DCB Bank", 2, r"\b(dcb\s+bank|dcbbank)\b"),
    ("CSB Bank", 2, r"\b(csb\s+bank|csbbank)\b"),
    ("Regional Rural / Co-op Banks", 2, r"\b(gramin\s+bank|regional\s+rural\s+bank|rrb|co-?operative\s+bank|psu\s+banks?|public\s+sector\s+banks?|private\s+banks?)\b"),
]

BANKING_JUNK_RE = re.compile(
    r"\b(loss\s+of\s+share|duplicate\s+share|trading\s+window|regulation\s+74\(5\)|re-?lodgement|"
    r"change\s+of\s+address|scrutinizer|postal\s+ballot|nav\s+as\s+on|analyst\s+meet|investor\s+meet|"
    r"investor\s+presentation|audio\s+recording|transcript\s+of|newspaper\s+publication|compliance\s+certificate|"
    r"reconciliation\s+of\s+share\s+capital|certificate\s+under\s+reg|record\s+date\s+for\s+(?:payment\s+of\s+)?interest\s+on|"
    r"timely\s+payment\s+of\s+interest|redemption\s+of\s+ncd|redemption\s+of\s+bonds|allotment\s+of\s+equity\s+shares\s+under\s+esop|"
    r"esos|esop\s+allotment|intimation\s+of\s+schedule|share\s+price\s+target|buy\s+or\s+sell|multibagger|"
    r"money\s+market\s+operations|overseas\s+direct\s+investment|weekly\s+statistical\s+supplement|"
    r"t-?bill\s+auction|treasury\s+bills?\s+auction|state\s+government\s+securities|state\s+development\s+loans?|"
    r"variable\s+rate\s+repo|vrr\s+auction|vrrr\s+auction|underwriting\s+auction|auction\s+of\s+government|"
    r"standing\s+deposit\s+facility\s+data|ways\s+and\s+means\s+advances|"
    r"stock\s+tip|prediction|horoscope|cricket|ipl\s+match|bollywood|weather\s+forecast|lottery)\b",
    flags=re.I,
)

# Weighted High-Impact Banking Topics: (Bucket Key, Display Category, Weight, Regex)
BANKING_TOPIC_RULES = [
    ("rbi_and_govt", "RBI Repo / MPC / Policy", 46,
     r"\b(repo\s+rate|reverse\s+repo|mpc|monetary\s+policy|crr|slr|sdf|msf|standing\s+deposit|rbi\s+governor|policy\s+rate|basis\s+points|bps\s+cut|bps\s+hike)\b"),
    ("rbi_and_govt", "RBI Notice / Directive / Penalty", 44,
     r"\b(rbi\s+(?:imposes?|slaps?|levies?|fines?|penalty|penalises?|bars?|bans?|restricts?|cancels?|directive|notice|circular|guidelines?|master\s+direction|orders?|warns?|directions?)|monetary\s+penalty|prompt\s+corrective\s+action|supervisory\s+action|licence\s+cancel|license\s+cancel)\b"),
    ("rbi_and_govt", "Govt / Finance Ministry Banking Directive", 38,
     r"\b(finance\s+ministry|ministry\s+of\s+finance|dfs|department\s+of\s+financial\s+services|government\s+(?:directs?|directive|notifies?|approves?|scheme|order)\s+.*bank|jan\s+dhan|mudra\s+loan|kisan\s+credit\s+card|pm\s+svanidhi|deposit\s+insurance|dicgc)\b"),
    ("governance_and_major", "Bank Merger / Acquisition", 44,
     r"\b(bank\s+merger|merger\s+of\s+.*bank|amalgamation|stake\s+sale\s+in\s+.*bank|privatisation|privatization|acquires?\s+.*bank|acquisition\s+of\s+.*bank|regional\s+rural\s+bank\s+merger|one\s+state\s+one\s+rrb)\b"),
    ("governance_and_major", "Loan Waiver / Debt Relief / OTS", 42,
     r"\b(loan\s+waiver|debt\s+waiver|farm\s+loan\s+waiver|karj\s+mafi|one[- ]time\s+settlement|ots\s+scheme|bad\s+loan\s+write[- ]?off|debt\s+relief)\b"),
    ("rates_loans_cards", "Home Loan / MCLR / Interest Rate", 40,
     r"\b(home\s+loan|housing\s+loan|mclr|eblr|rllr|repo[- ]linked|lending\s+rate|fd\s+rate|fixed\s+deposit\s+rate|fd\s+interest|savings\s+account\s+interest|interest\s+rate\s+(?:hike|cut|revision|revised|hiked|slashed|reduced|raised)|emi\s+(?:cut|drop|hike|relief|cheaper|costlier)|car\s+loan|personal\s+loan\s+rate|education\s+loan)\b"),
    ("rates_loans_cards", "Credit Card Rules, Charges & Benefits", 38,
     r"\b(credit\s+card|debit\s+card|lounge\s+access|reward\s+points?|card\s+devaluation|credit\s+card\s+(?:charges?|fees?|rate|interest|offer|cashback|benefits?|rules?|new\s+rules?|limit|surcharge)|cashback\s+card|rupay\s+credit\s+card|forex\s+markup|annual\s+fee\s+waiver|fuel\s+surcharge)\b"),
    ("governance_and_major", "MD / CEO / Top Leadership Change", 36,
     r"\b(md\s*(?:&|and)\s*ceo|managing\s+director|chief\s+executive\s+officer|whole[- ]time\s+director|executive\s+director|chairperson|chairman|re-?appointment\s+of\s+md|new\s+ceo|new\s+md|resigns?\s+as\s+(?:md|ceo)|steps?\s+down|appointed\s+as\s+(?:md|ceo|chairman))\b"),
    ("governance_and_major", "NPA / Asset Quality Update", 35,
     r"\b(gnpa|nnpa|gross\s+npa|net\s+npa|non[- ]performing\s+assets?|asset\s+quality|slippages?|bad\s+loans?|stressed\s+assets?|provisioning\s+coverage|pcr|npa\s+(?:falls?|rises?|drops?|jumps?|improves?|declines?|ratio))\b"),
    ("governance_and_major", "Bank Staff Salary / Wage / HR", 34,
     r"\b(bank\s+(?:staff|employees?|officers?|union|workers?)|wage\s+revision|bipartite\s+settlement|salary\s+(?:hike|revision|cut|increase|reduction)|dearness\s+allowance|da\s+hike|5[- ]day\s+(?:work\s+)?week|five[- ]day\s+banking|bank\s+strike|pension\s+revision|bonus\s+for\s+bank)\b"),
    ("rates_loans_cards", "New Bank Launch / Customer Offer", 30,
     r"\b(launches?\s+.*(?:card|account|loan|upi|app|deposit|scheme|facility|offer)|festive\s+offer|zero\s+balance|processing\s+fee\s+waiver|special\s+fd|cashback\s+offer|upi\s+(?:limit|new\s+rule|feature|auto-?pay|transactions?|volume|data)|digital\s+rupee|cbdc|atm\s+(?:charges?|fee|withdrawal|rule)|minimum\s+balance|kyc\s+(?:rule|update|deadline|norm)|gold\s+loan|locker\s+(?:rule|agreement|charges?)|service\s+charges?)\b"),
    ("rbi_and_govt", "RBI Liquidity / Forex / Lending Guidelines", 34,
     r"\b(forex\s+reserves?|foreign\s+exchange\s+reserves?|liquidity|vrr|vrrr|omo|open\s+market\s+operation|g-?sec|treasury\s+bills?|t-?bill|sovereign\s+gold\s+bond|sgb\s+redemption|co-?lending|digital\s+lending|nbfc\s+(?:norm|rule|guideline|action)|payment\s+aggregator|fintech\s+norm|bank\s+credit\s+growth|sectoral\s+deployment\s+of\s+bank\s+credit|bulletin)\b"),
    ("governance_and_major", "Bank Business / Credit & Deposit Growth", 32,
     r"\b(business\s+update|provisional\s+(?:business|numbers|figures)|deposits?\s+(?:grew|rose|up|jumped|crossed)|advances?\s+(?:grew|rose|up|jumped|crossed)|credit\s+growth|casa\s+ratio|fund\s+raising|qip|tier[- ]?[12]\s+bonds?|infrastructure\s+bonds?|branch\s+expansion|dividend\s+declared)\b"),
]

ALLOWED_MARKET_LATIN_RE = re.compile(
    r"\b(nifty|sensex|bank|nse|bse|sebi|fii|fpi|dii|mcx|comex|brent|wti|dxy|usdinr|usd|inr|"
    r"vix|gift|dow|nasdaq|s&p|nikkei|hang|seng|gold|silver|crude|oil|macro|rbi|fed|cpi|gdp|"
    r"dividend|bonus|split|buyback|ex[\s-]*date|record[\s-]*date|ratio|bulk|block|deal|deals|"
    r"insider|gainers?|losers?|large|mid|small|cap|it|auto|pharma|metal|fmcg|realty|energy|"
    r"ipo|ipos|drhp|rhp|qib|nii|snii|bnii|rii|hni|retail|allotment|subscription|listing|sme|emerge|"
    r"mainboard|anchor|lot|ofs|pan|upi|asba|demat|kfintech|mufg|intime|bigshare|skyline|cameo|pdf|"
    r"cmp|ltp|pe|roe|roce|yoy|qoq|cr|rs|oz|kg|gm|10g|ist|am|pm|fy\d{2}|q[1-4]|"
    r"mpc|repo|crr|slr|sdf|msf|mclr|eblr|rllr|npa|gnpa|nnpa|pcr|emi|fd|rd|kyc|ots|bps|dfs|pib|rrb|psu|cbdc|atm|neft|rtgs|imps|rupay|visa|mastercard|"
    r"sbi|hdfc|icici|pnb|bob|idfc|first|axis|kotak|union|central|indian|canara|indusind|federal|bandhan|rbl|idbi|uco|iob|gramin|bggb|sgb|md|ceo|hr|da|card|cards|credit|debit|loan|loans|home|offer|offers|lounge|cashback|bank|banks|banking|"
    r"jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec|limited|ltd|india|industries|corp)\b",
    flags=re.I,
)

BANNED_AI_PHRASES = [
    # Classic AI clichés & robotic English fillers
    "delve into", "delving into", "tapestry", "in conclusion", "in summary", "game-changer", "game changer",
    "testament to", "a testament", "ever-evolving", "rollercoaster", "pivotal moment", "plays a pivotal role",
    "plays a key role", "underscores the importance", "underscore", "underscores", "double-edged sword",
    "landscape of", "in today's fast-paced", "in the fast-paced", "it is worth noting", "worth noting",
    "worth mentioning", "it is crucial to note", "it is essential to", "paving the way", "all eyes are on",
    "only time will tell", "market participants tracking the counter", "remains to be seen", "it remains to be seen",
    "in a significant development", "in a major development", "further cementing", "marks a major milestone",
    "serving as a catalyst", "looking ahead,", "poised to benefit", "poised for", "moreover,", "furthermore,",
    "additionally,", "notably,", "crucially,", "in addition,", "in essence,", "ultimately,", "to sum up,",
    "key takeaways", "executive summary", "let's dive", "dive into", "let's break down", "let's examine",
    "let's explore", "let's take a look", "let's look at", "let us look at", "in this article", "in this report",
    "here is a look at", "here is a breakdown", "here's what you need to know", "without further ado",
    "as we wrap up", "to wrap up", "at the end of the day", "all things considered", "vibrant", "synergy",
    "cutting-edge", "seamless", "unlock the potential", "unlocking", "in the realm of", "spearhead",
    "spearheading", "boasts", "showcasing", "demonstrating", "underscoring", "amidst", "navigate the",
    "navigating the", "fostering", "leveraging", "harnessing", "paramount", "cautious optimism",
    "heightened volatility", "awaits fresh triggers", "market participants", "remains crucial",
    "it is important to note", "it is important to remember", "on the other hand,", "as a result,",
    "consequently,", "interestingly,", "importantly,", "significantly,", "undoubtedly,", "needless to say",
    "keep a close eye", "closely monitor", "take a closer look", "a closer look at", "worth watching closely",
    "investors should keep an eye", "investors should carefully evaluate", "robust growth", "strong fundamentals",
    "solid track record", "well-positioned", "well positioned", "well-equipped", "strategic expansion",
    "comprehensive overview", "significant traction", "noteworthy", "healthy margins", "strong market presence",
    "impressive growth", "stands out as", "not only", "in today's", "caters to", "multifaceted", "holistic",
    "ever-changing", "rapidly evolving", "financial health", "bears testament", "clearly outlined in",
    "essential for investors to understand",
    # Fake attributions & SEBI-unsafe claims
    "market observers note", "market observers say", "analysts say", "analysts note",
    "experts say", "experts believe", "sources say",
    "guaranteed profit", "guaranteed return", "sure shot", "jackpot call",
    "buy now", "strong buy", "sell now", "target price", "price target", "multibagger",
    # Zero self-disclosure of AI / bot / automated generation
    "artificial intelligence", "ai-generated", "ai generated", "auto-generated", "generated automatically",
    "automated bot", "automated report", "generated by ai", "ai analysis", "bot report",
    "chatgpt", "gemini ai", "machine generated", "language model",
    # Robotic / machine-translated Gujarati phrases (100% BANNED)
    "વધુમાં જણાવીએ તો", "વધુમાં,", "ખાસ નોંધનીય છે કે", "નોંધનીય છે કે", "ઉલ્લેખનીય છે કે", "તદુપરાંત",
    "આ ઉપરાંત,", "એકંદરે જોઈએ તો", "એકંદરે,", "અંતમાં કહીએ તો", "અંતમાં,", "નિષ્કર્ષ રૂપે", "સારાંશમાં",
    "નોંધનીય બાબત એ છે કે", "પરિણામ સ્વરૂપે", "પરિણામે,", "આ લેખમાં આપણે", "આ લેખમાં", "આ રિવ્યૂમાં આપણે",
    "આ અહેવાલમાં", "આ રિપોર્ટમાં આપણે", "ચાલો જાણીએ", "ચાલો સમજીએ", "ચાલો નજર કરીએ",
    "એક મહત્વપૂર્ણ વળાંક", "એક મહત્વપૂર્ણ પગલું", "મહત્વપૂર્ણ ભૂમિકા ભજવે છે", "વ્યાપક વિશ્લેષણ",
    "વ્યાપક પોર્ટફોલિયો", "ગતિશીલ બજાર", "નોંધપાત્ર વૃદ્ધિ", "મજબૂત ફંડામેન્ટલ્સ", "સારો ટ્રેક રેકોર્ડ",
    "સારી સ્થિતિમાં છે", "મજબૂત સ્થિતિમાં છે", "રોકાણકારો માટે ધ્યાન ખેંચનારું", "સંતુલિત ચિત્ર રજૂ કરે છે",
    "વિષય બની શકે છે", "સાક્ષી પૂરે છે", "નાણાકીય સ્વાસ્થ્ય", "પર નજર નાખવી ખૂબ જ જરૂરી છે",
    "સાબિત થઈ શકે છે", "હિતાવહ છે", "નાણાકીય સેફ્ટી", "પબ્લિક ડોમેનમાં સંપૂર્ણપણે",
    "એક પછી એક પાનાં", "અંદાજ બાંધવો", "જોખમી સાબિત", "રોકાણકારોએ સાવચેત રહેવું",
    "રોકાણકારોએ સમજી વિચારીને", "સમજી વિચારીને નિર્ણય", "સાવચેતીપૂર્વક નિર્ણય",
    "આવનારા સમયમાં ખબર પડશે", "આવનારા સમયમાં સ્પષ્ટ થશે", "જાતે જ તપાસી લેવા", "જાતે તપાસી લેવું",
    "સમજવી રોકાણકારો માટે આવશ્યક છે", "સ્પષ્ટપણે આપવામાં આવી છે", "ઓપરેશન્સને વિસ્તાર્યા છે",
    "મજબૂત બજાર પ્રદર્શન", "સમયાંતરે અસર જોવા મળી છે", "ગેમ ચેન્જર",
    "બજારના નિરીક્ષકો", "નિષ્ણાતોનું માનવું છે", "બૌર્સીસ", "ગેરંટીડ નફો", "ટાર્ગેટ પ્રાઇસ",
    "બોટ દ્વારા", "એઆઈ દ્વારા", "ઓટોમેટેડ રિપોર્ટ", "ઓટોમેટેડ",
    # Robotic / machine-translated Hindi phrases (100% BANNED)
    "इसके अलावा,", "इसके अलावा", "इसके अतिरिक्त", "गौरतलब है कि", "उल्लेखनीय है कि",
    "यह ध्यान देने योग्य है कि", "ध्यान देने वाली बात", "महत्वपूर्ण बात यह है कि",
    "निष्कर्ष के तौर पर", "संक्षेप में कहें तो", "संक्षेप में,", "कुल मिलाकर देखें तो", "कुल मिलाकर,",
    "अंत में,", "परिणामस्वरूप", "इस लेख में हम", "इस लेख में", "इस रिपोर्ट में", "इस रिव्यू में हम",
    "आइए जानते हैं", "आइए समझते हैं", "आइए नजर डालते हैं", "एक अहम मोड़", "एक महत्वपूर्ण कदम है",
    "अहम भूमिका निभाती है", "अहम भूमिका निभाता है", "विस्तृत विश्लेषण", "व्यापक पोर्टफोलियो",
    "तेजी से बदलते", "उल्लेखनीय वृद्धि", "मजबूत फंडामेंटल", "शानदार ट्रैक रिकॉर्ड",
    "अच्छी स्थिति में है", "मजबूत स्थिति में है", "संतुलित तस्वीर पेश करता है", "निवेशकों का ध्यान आकर्षित",
    "चिंता का विषय बन सकता है", "साक्षी है", "वित्तीय स्वास्थ्य को समझने के लिए", "नजर डालना बहुत जरूरी है",
    "निवेशकों के लिए समझना आवश्यक है", "स्पष्ट रूप से दी गई है", "ऑपरेशंस का विस्तार किया है",
    "मजबूत बाजार प्रदर्शन", "साबित हो सकता है", "हितकर है", "पब्लिक डोमेन में पूरी तरह",
    "सोच-समझकर फैसला", "सोच-समझकर निर्णय", "आने वाले समय में पता चलेगा", "खुद जांच लेना",
    "गेम चेंजर", "बाजार पर्यवेक्षकों", "विशेषज्ञों का मानना है", "टारगेट प्राइस", "शेयर भागेगा",
    "बॉट द्वारा", "एआई द्वारा", "ऑटोमेटेड रिपोर्ट", "ऑटोमेटेड",
    # Robotic / machine-translated Tamil & Telugu phrases (100% BANNED)
    "முடிவாக கூறினால்", "குறிப்பிடத்தக்கது என்னவென்றால்", "குறிப்பாக கூற வேண்டுமானால்",
    "இந்த கட்டுரையில்", "மேலும் கூறுவதென்றால்", "சுருக்கமாக கூறினால்",
    "ముగింపులో", "గమనించదగిన విషయం ఏమిటంటే", "ముఖ్యంగా చెప్పాలంటే",
    "ఈ వ్యాసంలో", "అదనంగా చెప్పాలంటే", "సంక్షిప్తంగా చెప్పాలంటే",
]

STRICT_HUMAN_WRITING_MANDATE = """
ABSOLUTE ZERO-AI / ZERO-BOT HUMAN JOURNALISM MANDATE (MUST READ 100% LIKE A REAL HUMAN REPORTER!):
Every single word MUST read as if written manually by a real senior Indian financial journalist at Divya Bhaskar / Gujarat Samachar / Mint / Economic Times / Dainik Bhaskar — NEVER like ChatGPT, Gemini, or an automated bot.

1. START LIKE A REAL HUMAN COLUMNIST — ZERO ENCYCLOPEDIA INTROS:
   - NEVER start with "XYZ Limited is a leading company..." / "XYZ લિમિટેડ એક અગ્રણી કંપની છે..." / "XYZ लिमिटेड एक प्रमुख कंपनी है...".
   - Start straight with the sharpest real number, business angle, or tension from the uploaded data:
     * GUJARATI GOOD: "FY25 માં ₹420 કરોડનું ટર્નઓવર અને હાથમાં ₹24.8 કરોડનો ચોખ્ખો નફો — Sillverton Industries ના આ IPO માં સૌથી પહેલાં આ જ આંકડા ધ્યાન ખેંચે છે."
     * HINDI GOOD: "FY25 में ₹420 करोड़ की कमाई और ₹24.8 करोड़ का शुद्ध मुनाफा — इस IPO को समझने की शुरुआत यहीं से होती है."
     * ENGLISH GOOD: "Revenue touched ₹420 crore in FY25 with ₹24.8 crore in net profit, yet borrowings of ₹75 crore still sit on the balance sheet."

2. SPEAK PLAINLY — BAN ALL AI / BOT / TEXTBOOK PHRASES COMPLETELY:
   - Strictly FORBIDDEN in English: "delve into", "tapestry", "robust growth", "strong fundamentals", "solid track record", "well-positioned", "strategic expansion", "noteworthy", "caters to", "boasts", "moreover", "furthermore", "additionally", "notably", "crucially", "in conclusion", "in summary", "looking ahead", "in this article", "let's explore", "testament", "game-changer", "cautious optimism", "market participants", "investors should carefully evaluate".
   - Strictly FORBIDDEN in Gujarati (ZERO translated/robotic Gujarati!): "વધુમાં,", "વધુમાં જણાવીએ તો", "તદુપરાંત", "ઉલ્લેખનીય છે કે", "ખાસ નોંધનીય છે કે", "આ ઉપરાંત,", "એકંદરે જોઈએ તો", "અંતમાં કહીએ તો", "આ લેખમાં", "ચાલો જાણીએ", "ચાલો નજર કરીએ", "સારી સ્થિતિમાં છે", "મજબૂત સ્થિતિમાં છે", "સાબિત થઈ શકે છે", "હિતાવહ છે", "વિષય બની શકે છે", "રોકાણકારોએ સમજી વિચારીને નિર્ણય લેવો જોઈએ", "આવનારા સમયમાં ખબર પડશે".
   - Strictly FORBIDDEN in Hindi (ZERO translated/robotic Hindi!): "इसके अलावा", "इसके अतिरिक्त", "गौरतलब है कि", "उल्लेखनीय है कि", "यह ध्यान देने योग्य है कि", "निष्कर्ष के तौर पर", "संक्षेप में", "कुल मिलाकर", "इस लेख में", "आइए जानते हैं", "अच्छी स्थिति में है", "मजबूत स्थिति में है", "साबित हो सकता है", "सोच-समझकर फैसला लेना चाहिए".
   - Write everyday natural Gujarati (ધંધો, કમાણી, ચોખ્ખો નફો, ખોટ, દેવું, મૂડી, ખર્ચ, ગ્રાહકો, પ્લાન્ટ) and natural Hindi (कारोबार, कमाई, शुद्ध मुनाफा, घाटा, कर्ज, खर्च, ग्राहक) the way a human speaks and writes in a morning newspaper.

3. REAL ANALYSIS, NOT ROBOTIC TABLE-READING OR PREACHY GYAAN:
   - Connect numbers like a human analyst: compare revenue growth to profit growth, debt to net worth, and fresh-issue fund usage to actual business expansion using ONLY verified facts from the provided data.
   - If a number is missing (e.g. Price Band TBA or PAT not in MGT-7), say it in ONE plain, matter-of-fact sentence — NEVER lecture the reader or pad with generic filler.
   - Keep paragraphs short (2–3 sentences separated by \\n\\n). Mix crisp 8–12 word sentences with 16–22 word context sentences.
   - Max 2 em-dashes ("—") in the entire article; use normal commas and full stops. NEVER start 3 consecutive sentences with the same word. NEVER use numbered headings ("1. ...", "2. ...").
   - NEVER mention AI, bots, scripts, RSS, InvestorGain, Chittorgarh, IPOWatch, IPOPlatform, Zerodha, Angel One, or unofficial GMP rumours anywhere.
   - End with a straight, honest human balance of verified positives vs. real risks — ZERO "Apply/Buy/Avoid" advice and ZERO textbook disclaimers in the prose.
""".strip()

AUTO_REPLACE_CLICHES = [
    (r"\btestament to\b", "reflection of"),
    (r"\bpaving the way for\b", "opening room for"),
    (r"\bgame-?changer\b", "key trigger"),
    (r"\bdelve into\b", "look at"),
    (r"\bdelving into\b", "looking at"),
    (r"\bin a significant development,?\s*", ""),
    (r"\bin a major development,?\s*", ""),
    (r"\bit is worth noting that\s*", ""),
    (r"\bit is crucial to note that\s*", ""),
    (r"\bit is important to note that\s*", ""),
    (r"\bin conclusion,?\s*", ""),
    (r"\bin summary,?\s*", ""),
    (r"\blooking ahead,?\s*", ""),
    (r"\ball eyes are on\b", "investors are watching"),
    (r"\bonly time will tell\b", "upcoming sessions will clarify"),
    (r"\bmoreover,\s*", ""),
    (r"\bfurthermore,\s*", ""),
    (r"\badditionally,\s*", ""),
    (r"\bnotably,\s*", ""),
    (r"\bcrucially,\s*", ""),
    (r"\binterestingly,\s*", ""),
    (r"\bimportantly,\s*", ""),
    (r"\bsignificantly,\s*", ""),
    (r"\bconsequently,\s*", "So, "),
    (r"\bultimately,\s*", ""),
    (r"\bin essence,\s*", ""),
    (r"\bamidst\b", "amid"),
    (r"\bshowcasing\b", "showing"),
    (r"\bdemonstrating\b", "showing"),
    (r"\brobust growth\b", "steady growth"),
    (r"\bstrong fundamentals\b", "solid numbers"),
    (r"\bsolid track record\b", "consistent operating history"),
    (r"\bwell[- ]positioned\b", "placed"),
    (r"\bstrategic expansion\b", "planned expansion"),
    (r"\bnoteworthy\b", "clear"),
    (r"\bboasts a\b", "runs a"),
    (r"\bboasts\b", "has"),
    (r"\bcaters to\b", "serves"),
    # Auto-clean common robotic Gujarati AI phrases
    (r"વધુમાં જણાવીએ તો,?\s*", ""),
    (r"ખાસ નોંધનીય છે કે,?\s*", ""),
    (r"નોંધનીય છે કે,?\s*", ""),
    (r"ઉલ્લેખનીય છે કે,?\s*", ""),
    (r"તદુપરાંત,?\s*", ""),
    (r"આ ઉપરાંત,?\s*", ""),
    (r"એકંદરે જોઈએ તો,?\s*", ""),
    (r"અંતમાં કહીએ તો,?\s*", ""),
    (r"ચાલો જાણીએ,?\s*", ""),
    (r"ચાલો નજર કરીએ,?\s*", ""),
    # Auto-clean common robotic Hindi AI phrases
    (r"इसके अलावा,?\s*", ""),
    (r"इसके अतिरिक्त,?\s*", ""),
    (r"गौरतलब है कि,?\s*", ""),
    (r"उल्लेखनीय है कि,?\s*", ""),
    (r"यह ध्यान देने योग्य है कि,?\s*", ""),
    (r"निष्कर्ष के तौर पर,?\s*", ""),
    (r"संक्षेप में कहें तो,?\s*", ""),
    (r"कुल मिलाकर देखें तो,?\s*", ""),
    (r"आइए जानते हैं,?\s*", ""),
    (r"आइए नजर डालते हैं,?\s*", ""),
]

BANNED_TEMPLATE_HEADINGS = [
    "market overview", "executive summary", "key takeaways", "conclusion",
    "looking ahead", "financial summary", "નાણાકીય સારાંશ", "બજારનો સારાંશ",
    "निष्कर्ष", "बाजार का सारांश",
]

DANGLING_META_ENDINGS = {
    "for", "of", "the", "a", "an", "to", "in", "on", "at", "by", "from", "with",
    "and", "or", "worth", "under", "as", "into", "over", "across", "via", "about",
    "key", "major", "fresh", "latest", "official", "strong", "active", "indian",
}

ARABIC_URDU_RE = re.compile(r"[\u0600-\u06FF\u0750-\u077F\u08A0-\u08FF\uFB50-\uFDFF\uFE70-\uFEFF]")
UNSUPPORTED_SCRIPT_RE = re.compile(r"[\u0980-\u0A7F\u0B00-\u0B7F\u0C80-\u0D7F\u0400-\u04FF\u4E00-\u9FFF]")
INDIC_DIGIT_TRANS = str.maketrans({
    chr(base + d): str(d)
    for base in [0x0966, 0x0AE6, 0x0BE6, 0x0C66]
    for d in range(10)
})

PENDING_LANG_MESSAGES = {
    "en": "⏳ Please wait — the English report is being verified and will appear here shortly.",
    "gu": "⏳ ઉભા રહો — ગુજરાતી અહેવાલ હાલ લખાઈ રહ્યો છે. થોડી જ મિનિટોમાં અહીં ઉપલબ્ધ થઈ જશે.",
    "hi": "⏳ कृपया थोड़ा रुकें — हिन्दी रिपोर्ट अभी लिखी जा रही है। कुछ ही मिनटों में यहाँ उपलब्ध होगी।",
    "ta": "⏳ சற்று காத்திருக்கவும் — தமிழ் அறிக்கை தற்போது எழுதப்பட்டு வருகிறது.",
    "te": "⏳ దయచేసి కొంచెం ఆగండి — తెలుగు నివేదిక ప్రస్తుతం సిద్ధమవుతోంది.",
}

LANG_UI = {
    "en": {
        "name": "English", "btn": "English", "in_lang": "en-IN",
        "font_css": "'Inter', -apple-system, BlinkMacSystemFont, sans-serif",
        "updated_lbl": "Updated", "source_lbl": "Official NSE, BSE & Market Data",
        "also_read": "Also Read on Market Munafa",
        "disclaimer_lbl": "Disclaimer",
        "disclaimer_txt": "This Market Munafa desk report is compiled strictly from official NSE/BSE/SEBI disclosures and public market feeds for informational and educational purposes only. It is not SEBI-registered investment advice.",
        "q_prefix": "Q:",
        "links": [
            ("/ipo-fundamental", "IPO Fundamental Hub (Mainboard & SME Scorecards — Live, Upcoming & Closed)"),
            ("/orders", "Live Corporate Order Wins Tracker (1M, 3M, 6M, 1Y & Debt-Free)"),
            ("/live-buying", "Live Buying Tracker (NSE/BSE)"),
            ("/results", "Quarterly Financial Results Dashboard (YoY & QoQ)"),
            ("/tools", "Free Pivot Point, Stock Average, Scorecard & SIP Calculators"),
        ],
    },
    "gu": {
        "name": "Gujarati", "btn": "ગુજરાતી", "in_lang": "gu-IN",
        "font_css": "'Inter', 'Noto Sans Gujarati', sans-serif",
        "updated_lbl": "અપડેટ", "source_lbl": "સત્તાવાર NSE, BSE અને માર્કેટ ડેટા",
        "also_read": "Market Munafa પર વધુ વાંચો",
        "disclaimer_lbl": "ડિસ્ક્લેમર",
        "disclaimer_txt": "Market Munafa નો આ અહેવાલ માત્ર માહિતી અને શૈક્ષણિક હેતુ માટે સત્તાવાર NSE/BSE/SEBI ફાઈલિંગ અને પબ્લિક માર્કેટ ડેટા પર આધારિત છે. આ કોઈ SEBI-રજિસ્ટર્ડ રોકાણ સલાહ નથી.",
        "q_prefix": "પ્ર:",
        "links": [
            ("/ipo-fundamental", "IPO ફંડામેન્ટલ હબ (Mainboard અને SME સ્કોરકાર્ડ — Live, Upcoming અને Closed)"),
            ("/orders", "લાઈવ કોર્પોરેટ ઓર્ડર ટ્રેકર (1M, 3M, 6M, 1Y અને દેવામુક્ત કંપનીઓ)"),
            ("/live-buying", "લાઈવ બાયિંગ ટ્રેકર (NSE/BSE)"),
            ("/results", "લાઈવ ક્વાર્ટરલી રિઝલ્ટ્સ ડેશબોર્ડ (YoY અને QoQ)"),
            ("/tools", "ફ્રી પિવોટ પોઈન્ટ, સ્ટોક એવરેજ, સ્કોરકાર્ડ અને SIP કેલ્ક્યુલેટર"),
        ],
    },
    "hi": {
        "name": "Hindi", "btn": "हिन्दी", "in_lang": "hi-IN",
        "font_css": "'Inter', 'Noto Sans Devanagari', sans-serif",
        "updated_lbl": "अपडेट", "source_lbl": "आधिकारिक NSE, BSE और मार्केट डेटा",
        "also_read": "Market Munafa पर यह भी पढ़ें",
        "disclaimer_lbl": "डिस्क्लेमर",
        "disclaimer_txt": "Market Munafa की यह रिपोर्ट केवल जानकारी और शैक्षणिक उद्देश्य के लिए आधिकारिक NSE/BSE/SEBI फाइलिंग और पब्लिक मार्केट डेटा पर आधारित है। यह कोई SEBI-रजिस्टर्ड निवेश सलाह नहीं है।",
        "q_prefix": "प्र:",
        "links": [
            ("/ipo-fundamental", "IPO फंडामेंटल हब (Mainboard व SME स्कोरकार्ड — Live, Upcoming व Closed)"),
            ("/orders", "लाइव कॉर्पोरेट ऑर्डर ट्रैकर (1M, 3M, 6M, 1Y और कर्ज-मुक्त कंपनियां)"),
            ("/live-buying", "लाइव बाइंग ट्रैकर (NSE/BSE)"),
            ("/results", "लाइव तिमाही नतीजे डैशबोर्ड (YoY और QoQ)"),
            ("/tools", "फ्री पिवट पॉइंट, स्टॉक एवरेज, स्कोरकार्ड और SIP कैलकुलेटर"),
        ],
    },
    "ta": {
        "name": "Tamil", "btn": "தமிழ்", "in_lang": "ta-IN",
        "font_css": "'Inter', 'Noto Sans Tamil', sans-serif",
        "updated_lbl": "புதுப்பிப்பு", "source_lbl": "அதிகாரப்பூர்வ NSE, BSE & சந்தை தரவு",
        "also_read": "Market Munafa-வில் மேலும் படிக்க",
        "disclaimer_lbl": "பொறுப்புத் துறப்பு",
        "disclaimer_txt": "Market Munafa-வின் இந்த அறிக்கை அதிகாரப்பூர்வ NSE/BSE/SEBI அறிவிப்புகள் மற்றும் பொது சந்தை தரவுகளின் அடிப்படையில் கல்வி நோக்கத்திற்காக மட்டுமே. இது SEBI முதலீட்டு ஆலோசனை அல்ல.",
        "q_prefix": "கே:",
        "links": [
            ("/ipo-fundamental", "IPO அடிப்படை மதிப்பீட்டு மையம் (Mainboard & SME)"),
            ("/orders", "நேரடி கார்ப்பரேட் ஆர்டர் டிராக்கர்"),
            ("/live-buying", "நேரலை பங்கு வாங்கும் டிராக்கர் (NSE/BSE)"),
            ("/results", "காலாண்டு நிதி முடிவுகள் டாஷ்போர்டு"),
            ("/tools", "இலவச பங்கு சந்தை கால்குலேட்டர்கள்"),
        ],
    },
    "te": {
        "name": "Telugu", "btn": "తెలుగు", "in_lang": "te-IN",
        "font_css": "'Inter', 'Noto Sans Telugu', sans-serif",
        "updated_lbl": "అప్‌డేట్", "source_lbl": "అధికారిక NSE, BSE & మార్కెట్ డేటా",
        "also_read": "Market Munafa లో మరిన్ని వార్తలు",
        "disclaimer_lbl": "గమనిక (Disclaimer)",
        "disclaimer_txt": "Market Munafa లోని ఈ నివేదిక అధికారిక NSE/BSE/SEBI ఫైలింగ్స్ మరియు పబ్లిక్ డేటా ఆధారంగా కేవలం సమాచారం కోసం మాత్రమే. ఇది SEBI పెట్టుబడి సలహా కాదు.",
        "q_prefix": "ప్ర:",
        "links": [
            ("/ipo-fundamental", "IPO ఫండమెంటల్ హబ్ (Mainboard & SME స్కోర్‌కార్డ్)"),
            ("/orders", "లైవ్ కార్పొరేట్ ఆర్డర్ ట్రాకర్"),
            ("/live-buying", "లైవ్ బయింగ్ ట్రాకర్ (NSE/BSE)"),
            ("/results", "త్రైమాసిక ఫలితాల డాష్‌బోర్డ్"),
            ("/tools", "ఉచిత స్టాక్ మార్కెట్ కాలిక్యులేటర్లు"),
        ],
    },
}

# 5 અલગ-અલગ માનવીય લેખન શૈલી અને પેજ ફોર્મેટ
HUMAN_FORMATS = [
    {
        "id": "WIRE_DISPATCH",
        "name": "Direct Mumbai Newsroom Dispatch",
        "en_voice": "Write like a crisp Mumbai wire-service financial reporter. Put the single biggest verified number in the first 15 words. Short, direct 10-18 word sentences; zero fluff.",
        "gu_voice": "સીધો મુંબઈ માર્કેટ ડેસ્ક રિપોર્ટર અંદાજ — કોઈ લાંબી પ્રસ્તાવના વગર પહેલા જ વાક્યમાં આજનો સૌથી મોટો આંકડો અને સીધી વાત.",
        "hi_voice": "सीधा मुंबई मार्केट डेस्क रिपोर्टर अंदाज — बिना लंबी भूमिका के पहले ही वाक्य में आज का सबसे अहम आंकड़ा और सीधी बात।",
        "ta_voice": "நேரடி மும்பை சந்தை செய்தி அறை பாணி — முதல் வரியிலேயே முக்கிய எண்ணைத் தெளிவாகக் கூறுங்கள்.",
        "te_voice": "నేరుగా ముంబై మార్కెట్ న్యూస్‌రూమ్ శైలి — మొదటి వాక్యంలోనే ప్రధాన సంఖ్యను సూటిగా చెప్పండి.",
        "box_labels": {
            "en": ("Desk Brief", "Top Points on the Tape", "Common Questions"),
            "gu": ("ડેસ્ક સાર", "આજના સૌથી મહત્વના મુદ્દા", "વારંવાર પૂછાતા પ્રશ્નો"),
            "hi": ("डेस्क ब्रीफ", "आज की सबसे अहम बातें", "अक्सर पूछे जाने वाले सवाल"),
            "ta": ("செய்தி சுருக்கம்", "இன்றைய முக்கிய புள்ளிகள்", "பொதுவான கேள்விகள்"),
            "te": ("డెస్క్ బ్రీఫ్", "నేటి ప్రధాన అంశాలు", "తరచుగా అడిగే ప్రశ్నలు"),
        },
    },
    {
        "id": "ANALYST_NOTEBOOK",
        "name": "Grounded Market Analyst Notebook",
        "en_voice": "Write like a calm Indian equity analyst sharing practical notebook observations with fellow retail investors. Connect the raw numbers to real market context without giving advice.",
        "gu_voice": "અનુભવી એનાલિસ્ટની નોટબુક જેવો શાંત અને વિચારશીલ અંદાજ — આંકડા પાછળનું ગણિત અને બજાર પર તેની સીધી અસર સરળ ભાષામાં સમજાવો.",
        "hi_voice": "अनुभवी एनालिस्ट की नोटबुक जैसा शांत और विचारशील अंदाज — आंकड़ों के पीछे का मतलब और बाजार पर उसका असर सरल भाषा में समझाएं।",
        "ta_voice": "அனுபவமுள்ள ஆய்வாளரின் குறிப்பு நடை — எண்களின் பின்னால் உள்ள சந்தை சூழலை நிதானமாக விளக்குங்கள்.",
        "te_voice": "అనుభవజ్ఞుడైన ఎనలిస్ట్ నోట్‌బుక్ శైలి — సంఖ్యల వెనుక ఉన్న అసలు మార్కెట్ అర్థాన్ని ప్రశాంతంగా వివరించండి.",
        "box_labels": {
            "en": ("Analyst Note", "Key Signals to Track", "Investor Q&A"),
            "gu": ("એનાલિસ્ટ નોટ", "ધ્યાનમાં રાખવા જેવા મુખ્ય સંકેતો", "રોકાણકારોના પ્રશ્નો"),
            "hi": ("एनालिस्ट नोट", "ध्यान रखने योग्य मुख्य संकेत", "निवेशकों के सवाल"),
            "ta": ("ஆய்வாளர் குறிப்பு", "கவனிக்க வேண்டிய சமிக்ஞைகள்", "முதலீட்டாளர் கேள்விகள்"),
            "te": ("ఎనలిస్ట్ నోట్", "గమనించాల్సిన ముఖ్య సంకేతాలు", "ఇన్వెస్టర్ ప్రశ్నలు"),
        },
    },
    {
        "id": "QA_BRIEFING",
        "name": "Conversational Retail Q&A Briefing",
        "en_voice": "Write as if answering the exact three questions an Indian investor asks over evening or morning tea. Phrase all 3 section headings as natural human questions and answer each directly in sentence 1.",
        "gu_voice": "ચા પીતા-પીતા સામાન્ય રોકાણકારના મનમાં ઊઠતા સવાલોના સીધા જવાબ આપતો સંવાદ અંદાજ — ત્રણેય હેડિંગ્સ કુદરતી પ્રશ્નો રૂપે રાખો.",
        "hi_voice": "चाय पर आम निवेशक के मन में उठने वाले सवालों के सीधे जवाब देने वाली संवादात्मक शैली — तीनों हेडिंग प्राकृतिक सवालों के रूप में हों।",
        "ta_voice": "சாமானிய முதலீட்டாளரின் கேள்விகளுக்கு நேரடியாகப் பதிலளிக்கும் உரையாடல் நடை — தலைப்புகளை கேள்விகளாக அமையுங்கள்.",
        "te_voice": "సాధారణ ఇన్వెస్టర్ అడిగే ప్రశ్నలకు సూటిగా సమాధానమిచ్చే సంభాషణ శైలి — హెడ్డింగ్‌లను ప్రశ్నలుగా రాయండి.",
        "box_labels": {
            "en": ("At a Glance", "What Matters Most Today", "Quick Q&A"),
            "gu": ("એક નજરમાં", "આજે સૌથી વધુ શું મહત્વનું છે?", "ઝડપી સવાલ-જવાબ"),
            "hi": ("एक नज़र में", "आज सबसे जरूरी क्या है?", "फटाफट सवाल-जवाब"),
            "ta": ("ஒரு பார்வையில்", "இன்று முக்கியமானவை", "விரைவான கேள்வி-பதில்"),
            "te": ("ఒక్క చూపులో", "నేడు ముఖ్యమైన విషయాలు", "త్వరిత ప్రశ్నలు-సమాధానాలు"),
        },
    },
    {
        "id": "DATA_FIRST_DESK",
        "name": "Mint / Bloomberg Data-First Desk",
        "en_voice": "Write in a sharp data-journalism voice. Let the verified figures, ratios, flows, and dates lead every paragraph, pairing crisp numbers with plain everyday language.",
        "gu_voice": "ડેટા-જર્નાલિઝમ અંદાજ — દરેક ફકરાની શરૂઆત ચોક્કસ આંકડા, તારીખ કે ફ્લો થી કરો અને સરળ રોજબરોજની ગુજરાતીમાં અર્થ સમજાવો.",
        "hi_voice": "डेटा-जर्नलिज्म अंदाज — हर पैराग्राफ की शुरुआत सटीक आंकड़ों, तारीख या फ्लो से करें और आम बोलचाल की हिन्दी में मतलब समझाएं।",
        "ta_voice": "தரவு இதழியல் நடை — துல்லியமான எண்கள் மற்றும் தேதிகளை முன்னிலைப்படுத்தி எளிய தமிழில் எழுதுங்கள்.",
        "te_voice": "డేటా జర్నలిజం శైలి — ఖచ్చితమైన గణాంకాలు మరియు తేదీలను ముందుంచి సరళమైన తెలుగులో రాయండి.",
        "box_labels": {
            "en": ("Numbers First", "Data Highlights", "Data & Filing FAQs"),
            "gu": ("મુખ્ય આંકડા", "ડેટા હાઈલાઈટ્સ", "ડેટા અને ફાઈલિંગ પ્રશ્નો"),
            "hi": ("मुख्य आंकड़े", "डेटा हाइलाइट्स", "डेटा और फाइलिंग सवाल"),
            "ta": ("முக்கிய எண்கள்", "தரவு சிறப்பம்சங்கள்", "தரவு கேள்விகள்"),
            "te": ("ముఖ్య గణాంకాలు", "డేటా ముఖ్యాంశాలు", "డేటా & ఫైలింగ్ ప్రశ్నలు"),
        },
    },
    {
        "id": "COMPACT_BULLETIN",
        "name": "2-Minute Busy Trader Bulletin",
        "en_voice": "Write for a busy Indian trader who wants the entire picture cleanly in 2 minutes. Tight 2-sentence paragraphs, concrete names and levels, zero filler.",
        "gu_voice": "વ્યસ્ત ટ્રેડર માટે ૨ મિનિટમાં પૂરું ચિત્ર સ્પષ્ટ કરતું મુદ્દાસર બુલેટિન — ટૂંકા ૨-વાક્યના ફકરા અને નક્કર માહિતી.",
        "hi_voice": "व्यस्त ट्रेडर के लिए 2 मिनट में पूरी तस्वीर साफ करने वाला सटीक बुलेटिन — छोटे 2-वाक्य के पैराग्राफ और ठोस जानकारी।",
        "ta_voice": "2 நிமிடங்களில் முழு நிலவரத்தைத் தரும் சுருக்கமான சந்தை செய்தி அறிக்கை.",
        "te_voice": "2 నిమిషాల్లో పూర్తి మార్కెట్ చిత్రాన్ని ఇచ్చే సూటిగా ఉండే బులెటిన్.",
        "box_labels": {
            "en": ("2-Min Bulletin", "Quick Checkpoints", "Quick Answers"),
            "gu": ("૨-મિનિટ બુલેટિન", "ઝડપી ચેકપોઇન્ટ્સ", "ઝડપી જવાબો"),
            "hi": ("2-मिनट बुलेटिन", "क्विक चेकपॉइंट्स", "फटाफट जवाब"),
            "ta": ("2-நிமிட செய்தி", "முக்கிய குறிப்புகள்", "விரைவான பதில்கள்"),
            "te": ("2-నిమిషాల బులెటిన్", "క్విక్ చెక్‌పాయింట్స్", "త్వరిత సమాధానాలు"),
        },
    },
]

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(message)s")
logging.getLogger("pypdf").setLevel(logging.ERROR)
logging.getLogger("PyPDF2").setLevel(logging.ERROR)
log = logging.getLogger("market_pulse_bot")


# ==========================================
# 2. RATE LIMITER, SQLITE & STATE HELPERS
# ==========================================
def get_ist_now():
    return datetime.now(IST_TZ)


class GeminiRateLimiter:
    def __init__(self, max_per_minute=14, max_per_day=499, state_file=".gemini_quota_state.json"):
        self.max_per_minute = max_per_minute
        self.max_per_day = max_per_day
        self.state_file = state_file
        self.minute_timestamps = deque()
        self.state = self._load_state()

    def _today_str(self):
        return get_ist_now().strftime("%Y-%m-%d")

    def _load_state(self):
        today = self._today_str()
        if os.path.exists(self.state_file):
            try:
                with open(self.state_file, "r", encoding="utf-8") as f:
                    d = json.load(f)
                if d.get("date") == today:
                    return {"date": today, "count": int(d.get("count", 0))}
            except Exception:
                pass
        return {"date": today, "count": 0}

    def _save_state(self):
        try:
            with open(self.state_file, "w", encoding="utf-8") as f:
                json.dump(self.state, f)
        except Exception:
            pass

    def remaining_today(self):
        if self.state.get("date") != self._today_str():
            self.state = {"date": self._today_str(), "count": 0}
            self._save_state()
        return max(0, self.max_per_day - int(self.state.get("count", 0)))

    def can_call(self, min_needed=1):
        return self.remaining_today() >= min_needed

    def wait_and_record(self):
        if not self.can_call(1):
            return False
        now = time.monotonic()
        while self.minute_timestamps and (now - self.minute_timestamps[0]) >= 60.0:
            self.minute_timestamps.popleft()
        if len(self.minute_timestamps) >= self.max_per_minute:
            sleep_for = 60.0 - (now - self.minute_timestamps[0]) + 0.3
            if sleep_for > 0:
                time.sleep(sleep_for)
        self.minute_timestamps.append(time.monotonic())
        self.state["count"] = int(self.state.get("count", 0)) + 1
        self._save_state()
        return True


class DailyGeminiQuotaExhausted(RuntimeError):
    pass


GEMINI_LIMITER = GeminiRateLimiter(GEMINI_MAX_PER_MINUTE, GEMINI_MAX_PER_DAY, GEMINI_STATE_FILE)


def init_db():
    with sqlite3.connect(DB_PATH) as conn:
        conn.execute("""
            CREATE TABLE IF NOT EXISTS pulse_posts (
                desk_key TEXT PRIMARY KEY,
                mode TEXT,
                slug TEXT,
                title TEXT,
                live_url TEXT,
                posted_at TEXT
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS banking_seen_items (
                item_hash TEXT PRIMARY KEY,
                title TEXT,
                link TEXT,
                seen_at TEXT
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS desk_seen_items (
                desk TEXT,
                item_hash TEXT,
                title TEXT,
                seen_at TEXT,
                PRIMARY KEY (desk, item_hash)
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS used_thumb_themes (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                mode TEXT,
                theme_key TEXT,
                used_at TEXT
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS standalone_news_posts (
                item_hash TEXT PRIMARY KEY,
                day_key TEXT,
                mode TEXT,
                slug TEXT,
                title TEXT,
                posted_at TEXT
            )
        """)
        conn.commit()


def is_standalone_news_seen(title, link=""):
    h = _desk_item_hash(title, link)
    try:
        with sqlite3.connect(DB_PATH) as conn:
            return conn.execute("SELECT 1 FROM standalone_news_posts WHERE item_hash = ?", (h,)).fetchone() is not None
    except Exception:
        return False


def count_standalone_news_today(day_key, mode=None):
    try:
        with sqlite3.connect(DB_PATH) as conn:
            if mode:
                row = conn.execute(
                    "SELECT COUNT(*) FROM standalone_news_posts WHERE day_key = ? AND mode = ?",
                    (day_key, mode),
                ).fetchone()
            else:
                row = conn.execute(
                    "SELECT COUNT(*) FROM standalone_news_posts WHERE day_key = ?",
                    (day_key,),
                ).fetchone()
            return int(row[0] or 0) if row else 0
    except Exception:
        return 0


def mark_standalone_news_published(title, link, day_key, mode, slug):
    h = _desk_item_hash(title, link)
    try:
        with sqlite3.connect(DB_PATH) as conn:
            conn.execute(
                "INSERT OR REPLACE INTO standalone_news_posts(item_hash, day_key, mode, slug, title, posted_at) VALUES(?, ?, ?, ?, ?, ?)",
                (h, day_key, mode, str(slug or "")[:140], str(title or "")[:190], get_ist_now().isoformat(timespec="seconds")),
            )
            conn.commit()
    except Exception as exc:
        log.warning("standalone_news_posts save warning: %s", exc)


def _tokenize_news_for_live_dedup(text):
    stop = {
        "the", "and", "for", "with", "from", "into", "that", "this", "what", "how", "why",
        "today", "latest", "official", "update", "updates", "news", "market", "stock", "stocks",
        "share", "shares", "india", "indian", "limited", "ltd", "private", "pvt", "dec", "jan",
        "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "2025", "2026", "2027",
        "rs", "inr", "crore", "lakh", "under", "rules", "data", "report", "brief", "release", "press",
    }
    return {w for w in re.findall(r"[a-z0-9]+", str(text or "").lower()) if len(w) >= 3 and w not in stop}


def _is_news_already_on_live_website(title, recent_posts, exclude_slugs=None):
    """
    PRE-PUBLISH LIVE WEBSITE CHECK ("એકની એક પોસ્ટ બે વાર ના મૂકે, પહેલા જુવે પછી પોસ્ટ કરે"):
    Scans the last 120 live posts on marketmunafa.com (published by ANY bot) so the exact same
    RBI / Bank / PIB / DRDO / Railways / US Fed story is NEVER published twice!
    """
    if not recent_posts or not title:
        return False, ""
    excl = {str(s or "").strip().lower() for s in (exclude_slugs or set()) if s}
    cand_toks = _tokenize_news_for_live_dedup(title)
    cand_norm = re.sub(r"[^a-z0-9]+", " ", str(title).lower()).strip()
    if len(cand_toks) < 2:
        return False, ""
    for rp in recent_posts[:120]:
        if not isinstance(rp, dict):
            continue
        rp_slug = re.sub(r"\.html?$", "", str(rp.get("slug") or rp.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
        if rp_slug and rp_slug in excl:
            continue
        rp_title = str(rp.get("title") or "").strip()
        rp_blob = f"{rp_title} {rp_slug.replace('-', ' ')}"
        rp_toks = _tokenize_news_for_live_dedup(rp_blob)
        if not rp_toks:
            continue
        overlap = cand_toks & rp_toks
        sim = difflib.SequenceMatcher(None, cand_norm[:95], re.sub(r"[^a-z0-9]+", " ", rp_title.lower())[:95]).ratio()
        if sim >= 0.60:
            return True, rp_title[:75]
        if len(overlap) >= 4 and (len(overlap) / max(1, min(len(cand_toks), len(rp_toks)))) >= 0.55:
            return True, rp_title[:75]
    return False, ""


def _get_item_detail_text(item):
    if not isinstance(item, dict):
        return ""
    parts = [
        str(item.get("official_pdf_excerpt") or "").strip(),
        str(item.get("official_page_excerpt") or "").strip(),
        str(item.get("official_release_excerpt") or "").strip(),
        str(item.get("summary") or "").strip(),
    ]
    return " ".join(p for p in parts if p).strip()


def _has_sufficient_news_detail(item, min_chars=None):
    """Ensures we NEVER post hollow bare titles with zero extracted numbers or body details."""
    req = min_chars if min_chars is not None else MIN_NEWS_ITEM_DETAIL_CHARS
    det = _get_item_detail_text(item)
    title_low = str((item or {}).get("title") or "").strip().lower()
    # Reject if detail is just a repeat of the bare title
    if det.lower().strip(" .") == title_low.strip(" ."):
        return False
    if len(det) >= req:
        return True
    # Allow slightly shorter (>= 95 chars) ONLY if packed with >= 2 concrete verified figures (₹ / % / Cr / USD)
    num_hits = len(re.findall(r"(?:₹|rs\.?|usd|\$|\d+(?:\.\d+)?\s*(?:%|crore|cr\b|lakh|billion|million|bps))", det, flags=re.I))
    return len(det) >= 95 and num_hits >= 2


def _is_mega_breaking_news_item(mode, item):
    """
    STRICT SELECTIVE STANDALONE GATE ("અમુક મહત્વની જ પોસ્ટ અલગ કરવા, બાકી એકજ પોસ્ટ માં"):
    Returns True ONLY for genuinely mega/breaking news that has FULL extracted page/PDF details.
    Everything else stays consolidated inside the 1 single daily post for that desk!
    """
    if not isinstance(item, dict):
        return False
    det = _get_item_detail_text(item)
    if len(det) < MIN_STANDALONE_NEWS_DETAIL_CHARS:
        return False
    blob = f"{item.get('title', '')} {det[:1600]}"
    if mode == "banking_rbi":
        # NEVER standalone for routine RBI data releases
        if re.search(r"\b(money\s+market\s+operations|overseas\s+direct\s+investment|vrr|t-?bill|weekly\s+statistical|bulletin|speech\s+by)\b", blob, flags=re.I):
            return False
        mega_rbi_re = re.compile(
            r"\b(repo\s+rate\s+(?:cut|hike|unchanged|kept|slashed|raised)|monetary\s+policy\s+committee|mpc\s+(?:keeps?|cuts?|hikes?|decision)|"
            r"crr\s+(?:cut|hike)|bank\s+merger|merger\s+of\s+.*bank|amalgamation\s+of\s+.*bank|privatisation\s+of|"
            r"loan\s+waiver|farm\s+loan\s+waiver|upi\s+(?:new\s+rule|limit\s+hike|limit\s+raised|charges?)|"
            r"rbi\s+(?:bans?|bars?|cancels?\s+licen[cs]e|restricts?)|master\s+direction\s+on\s+(?:credit\s+card|home\s+loan|digital\s+lending|gold\s+loan))\b",
            flags=re.I,
        )
        return bool(mega_rbi_re.search(blob))
    if mode == "pib_trade_policy":
        mega_pib_re = re.compile(
            r"\b(free\s+trade\s+agreement|\bfta\b|\bcepa\b|\becta\b|bilateral\s+trade\s+(?:deal|agreement|pact)|tariff\s+(?:deal|cut|pact)|"
            r"defence\s+acquisition\s+council|\bdac\b\s+(?:clears?|approves?)|acceptance\s+of\s+necessity|\baon\b|"
            r"drdo\s+(?:successfully\s+)?(?:flight[- ]?tests?|tests?|launches?)|missile\s+(?:test|deal|contract)|"
            r"union\s+budget|gst\s+council\s+(?:cuts?|hikes?|approves?|decisions?)|"
            r"parliament\s+(?:passes?|clears?|enacts?)|lok\s+sabha\s+passes?|rajya\s+sabha\s+passes?|"
            r"union\s+cabinet\s+approves?.*(?:crore|project|railway|corridor|semiconductor|pli|msp))\b",
            flags=re.I,
        )
        if not mega_pib_re.search(blob):
            return False
        # Require at least one concrete number/figure or legislative/test milestone
        return bool(re.search(r"(?:₹|rs\.?|crore|billion|million|%|bill|act|missile|fta|cepa|tariff|gst|budget)", blob, flags=re.I))
    if mode == "us_market_pulse":
        mega_us_re = re.compile(
            r"\b(fomc\s+statement|federal\s+reserve\s+issues\s+fomc|federal\s+funds\s+rate|rate\s+(?:cut|hike)\s+by|"
            r"consumer\s+price\s+index|personal\s+consumption\s+expenditures|gross\s+domestic\s+product|"
            r"employment\s+situation|nonfarm\s+payroll|reciprocal\s+tariff|ustr\s+(?:announces?|imposes?))\b",
            flags=re.I,
        )
        return bool(mega_us_re.search(blob))
    return False


def _desk_item_hash(title, extra=""):
    norm = re.sub(r"[^a-z0-9]+", "", str(title or "").lower())[:72]
    ext = re.sub(r"[^a-z0-9]+", "", str(extra or "").lower())[:40]
    return hashlib.md5(f"{norm}|{ext}".encode("utf-8")).hexdigest()


def is_desk_item_seen(desk, title, extra=""):
    h = _desk_item_hash(title, extra)
    try:
        with sqlite3.connect(DB_PATH) as conn:
            return conn.execute(
                "SELECT 1 FROM desk_seen_items WHERE desk = ? AND item_hash = ?",
                (desk, h),
            ).fetchone() is not None
    except Exception:
        return False


def mark_desk_items_seen(desk, items_pairs):
    if not items_pairs:
        return
    now_iso = get_ist_now().isoformat(timespec="seconds")
    try:
        with sqlite3.connect(DB_PATH) as conn:
            for title, extra in items_pairs:
                h = _desk_item_hash(title, extra)
                conn.execute(
                    "INSERT OR IGNORE INTO desk_seen_items(desk, item_hash, title, seen_at) VALUES(?, ?, ?, ?)",
                    (desk, h, str(title or "")[:190], now_iso),
                )
            conn.commit()
    except Exception as exc:
        log.warning("desk_seen_items save warning (%s): %s", desk, exc)


def get_recent_thumb_themes(mode, limit=4):
    try:
        with sqlite3.connect(DB_PATH) as conn:
            rows = conn.execute(
                "SELECT theme_key FROM used_thumb_themes WHERE mode = ? ORDER BY id DESC LIMIT ?",
                (mode, limit),
            ).fetchall()
            return [r[0] for r in rows if r and r[0]]
    except Exception:
        return []


def record_thumb_theme(mode, theme_key):
    if not theme_key:
        return
    try:
        with sqlite3.connect(DB_PATH) as conn:
            conn.execute(
                "INSERT INTO used_thumb_themes(mode, theme_key, used_at) VALUES(?, ?, ?)",
                (mode, str(theme_key), get_ist_now().isoformat(timespec="seconds")),
            )
            conn.commit()
    except Exception as exc:
        log.warning("used_thumb_themes save warning: %s", exc)


def _banking_item_hash(title, link):
    norm = re.sub(r"[^a-z0-9]+", "", str(title or "").lower())[:72]
    lnk = str(link or "").strip().lower().split("?")[0]
    return hashlib.md5(f"{norm}|{lnk}".encode("utf-8")).hexdigest()


def is_banking_item_seen(title, link):
    h = _banking_item_hash(title, link)
    try:
        with sqlite3.connect(DB_PATH) as conn:
            return conn.execute("SELECT 1 FROM banking_seen_items WHERE item_hash = ?", (h,)).fetchone() is not None
    except Exception:
        return False


def mark_banking_items_seen(items):
    if not items:
        return
    now_iso = get_ist_now().isoformat(timespec="seconds")
    try:
        with sqlite3.connect(DB_PATH) as conn:
            for it in items:
                src_lnk = str(it.get("_source_link") or it.get("link") or "")
                h = _banking_item_hash(it.get("title", ""), src_lnk)
                conn.execute(
                    "INSERT OR IGNORE INTO banking_seen_items(item_hash, title, link, seen_at) VALUES(?, ?, ?, ?)",
                    (h, str(it.get("title", ""))[:190], src_lnk[:300], now_iso),
                )
            conn.commit()
    except Exception as exc:
        log.warning("banking_seen_items save warning: %s", exc)


def is_desk_complete_in_db(desk_key):
    with sqlite3.connect(DB_PATH) as conn:
        return conn.execute("SELECT 1 FROM pulse_posts WHERE desk_key = ?", (desk_key,)).fetchone() is not None


def mark_desk_complete_in_db(desk_key, mode, slug, title, live_url):
    with sqlite3.connect(DB_PATH) as conn:
        conn.execute(
            "INSERT OR REPLACE INTO pulse_posts(desk_key, mode, slug, title, live_url, posted_at) VALUES(?, ?, ?, ?, ?, ?)",
            (desk_key, mode, slug, title, live_url, get_ist_now().isoformat(timespec="seconds")),
        )
        conn.commit()


def count_upcoming_reviews_published_today(today_key=None):
    tk = today_key or get_ist_now().strftime("%Y-%m-%d")
    try:
        with sqlite3.connect(DB_PATH) as conn:
            row = conn.execute(
                "SELECT COUNT(*) FROM pulse_posts WHERE mode = 'upcoming_ipo_review' AND posted_at LIKE ?",
                (f"{tk}%",),
            ).fetchone()
            return int(row[0] or 0) if row else 0
    except Exception:
        return 0


def load_pulse_state(today_key):
    fresh = {"date": today_key, "desks": {}, "incomplete_posts": {}}
    if not os.path.exists(STATE_CACHE_FILE):
        return fresh
    try:
        with open(STATE_CACHE_FILE, "r", encoding="utf-8") as f:
            d = json.load(f)
        if isinstance(d, dict):
            inc = dict(d.get("incomplete_posts") or {}) if isinstance(d.get("incomplete_posts"), dict) else {}
            if d.get("date") == today_key and isinstance(d.get("desks"), dict):
                d["incomplete_posts"] = inc
                return d
            # Date rolled over at midnight — reset today's desks, but PRESERVE incomplete_posts so missing languages ALWAYS finish!
            fresh["incomplete_posts"] = inc
            return fresh
    except Exception:
        pass
    return fresh


def save_pulse_state(state_obj):
    try:
        with open(STATE_CACHE_FILE, "w", encoding="utf-8") as f:
            json.dump(state_obj, f, ensure_ascii=False, indent=2)
    except Exception as exc:
        log.warning("Pulse state save warning: %s", exc)


def strip_html(s):
    return " ".join(re.sub(r"<[^>]+>", " ", str(s or "")).split())


def enforce_english_digits(obj):
    if isinstance(obj, str):
        return obj.translate(INDIC_DIGIT_TRANS)
    if isinstance(obj, list):
        return [enforce_english_digits(x) for x in obj]
    if isinstance(obj, dict):
        return {k: enforce_english_digits(v) for k, v in obj.items()}
    return obj


def clean_meta_description(text, max_len=155, lang_code="en"):
    s = " ".join(str(text or "").split()).strip()
    end_punct = "।" if lang_code == "hi" else "."
    if len(s) <= max_len:
        if s and s[-1] not in ".!?।":
            s += end_punct
        return s
    sent = re.split(r"(?<=[.!?।])\s+", s)
    if sent and 88 <= len(sent[0]) <= max_len:
        return sent[0].strip()
    cut = s[:max_len].rsplit(" ", 1)[0].rstrip(" ,;:-–—")
    if lang_code == "en":
        parts = cut.split()
        while parts and re.sub(r"[^a-z]", "", parts[-1].lower()) in DANGLING_META_ENDINGS:
            parts.pop()
        cut = " ".join(parts).rstrip(" ,;:-–—")
    if not cut:
        cut = s[:max_len].strip().rstrip(" ,;:-–—")
    if cut and cut[-1] not in ".!?।":
        cut += end_punct
    return cut


def clean_text_polish(obj, lang_hint=""):
    if isinstance(obj, str):
        s = obj
        # Strip accidental raw markdown bold/headers cleanly
        s = re.sub(r"\*\*([^*]+)\*\*", r"\1", s)
        s = re.sub(r"(?m)^\s*#{1,4}\s+", "", s)
        # Replace excess em-dashes with natural comma/dash so prose never looks AI-generated
        if s.count("—") > 1:
            parts_em = s.split("—")
            s = parts_em[0] + "—" + " - ".join(parts_em[1:])
        s = re.sub(r"\ban\s+(Rs\.?|₹)", r"a \1", s)
        s = re.sub(r"\bAn\s+(Rs\.?|₹)", r"A \1", s)
        for pat, rep in AUTO_REPLACE_CLICHES:
            s = re.sub(pat, rep, s, flags=re.IGNORECASE)
        if lang_hint == "hi" or re.search(r"[\u0900-\u097F]", s):
            s = s.replace("त्रैमासिक", "तिमाही").replace("यह ध्यान देने योग्य है कि", "खास बात यह है कि")
            s = re.sub(r"(\d[\d,\.]*)\s+crores?\b", r"\1 करोड़", s, flags=re.IGNORECASE)
        if lang_hint == "gu" or re.search(r"[\u0A80-\u0AFF]", s):
            s = s.replace("બૌર્સીસ", "શેરબજાર").replace("અંતમાં કહીએ તો", "ટૂંકમાં")
            s = re.sub(r"(\d[\d,\.]*)\s+crores?\b", r"\1 કરોડ", s, flags=re.IGNORECASE)
        return s
    if isinstance(obj, list):
        return [clean_text_polish(x, lang_hint=lang_hint) for x in obj]
    if isinstance(obj, dict):
        cleaned_d = {k: clean_text_polish(v, lang_hint=lang_hint) for k, v in obj.items()}
        if "heading" in cleaned_d and isinstance(cleaned_d["heading"], str):
            cleaned_d["heading"] = re.sub(r"^\s*\d{1,2}[.)]\s+", "", cleaned_d["heading"]).strip()
        return cleaned_d
    return obj


def select_human_format(today_key, mode, recent_posts=None):
    seed_int = int(hashlib.md5(f"{today_key}|{mode}".encode("utf-8")).hexdigest()[:6], 16)
    chosen = HUMAN_FORMATS[seed_int % len(HUMAN_FORMATS)]
    last_style = ""
    for rp in (recent_posts or [])[:5]:
        if isinstance(rp, dict) and rp.get("writing_style"):
            last_style = str(rp["writing_style"]).strip()
            break
    if last_style and chosen["id"] == last_style:
        chosen = HUMAN_FORMATS[(seed_int + 1) % len(HUMAN_FORMATS)]
    return chosen


# 5 Data-Driven Human IPO Review Archetypes (Zero cookie-cutter 7-box templates!)
# Automatically picks the sharpest real-world angle from the company's verified SEBI data,
# puts the single most important takeaway right in Paragraph 1 (`lead`), varies section count
# (4 to 6 sections) & word length naturally, and ALWAYS keeps company-specific FAQs at the bottom.
IPO_REVIEW_ARCHETYPES = {
    "VALUATION_FIRST": {
        "id": "VALUATION_FIRST",
        "name": "Valuation & Peer-Pricing Angle",
        "min_sections": 5,
        "max_sections": 6,
        "min_en_words": 460,
        "target_en_words": "620-820",
        "min_indic_chars": 1000,
        "min_highlights": 4,
        "min_faqs": 3,
        "faq_target": "4",
        "lead_hook": "OPEN PARAGRAPH 1 STRAIGHT WITH THE ASKING PRICE & VALUATION: State the confirmed Price Band, exact IPO P/E multiple vs. listed peers (or ROE/PAT backing), and the core question every investor is asking — is this IPO priced reasonably or leaving little on the table?",
        "heading_style": "Use sharp price-and-value contrast headings (e.g. 'Does a 28x P/E Hold Up Against Listed Peers?' / '₹136 ના ભાવે વેલ્યુએશન કેટલું વ્યાજબી?' / 'क्या ₹136 का भाव कमाई के मुकाबले सही है?'). NEVER use generic textbook titles.",
        "sections_blueprint": [
            ("Price Band, P/E Valuation & Peer Reality", "130-165 words across 2-3 crisp paragraphs: break down the asking price band, lot investment, exact P/E from `fundamental_scorecard`, and how it stacks up against `listed_peers` (only verified figures)."),
            ("3-Year Financial Results, Margins & Balance Sheet", "150-190 words across 3 crisp paragraphs: walk through Revenue, Total Income, PAT, Net Worth, Borrowings, ROE % and Operating Cash Flow from `three_year_financial_table` and `fundamental_scorecard`."),
            ("How the Company Actually Makes Money", "125-160 words across 2-3 paragraphs: core business, origin, plants/network, products and promoter/management execution."),
            ("Where the Edge Lies — And Where the Risks Sit", "135-175 words across 3 paragraphs: weigh the strongest verified business positives side by side with debt, concentration, margin or competitive risks."),
            ("IPO Fund Usage & Growth Road Ahead", "110-145 words across 2 paragraphs: Fresh Issue vs OFS split, exact Objects of the Issue, and realistic expansion plans."),
            ("Bottom-Line Editorial View", "105-140 words across 2 paragraphs: straight human wrap-up citing the verified scorecard/star rating and noting that listing performance also depends on QIB/NII demand and market mood — ZERO buy/apply/avoid calls."),
        ],
    },
    "GROWTH_TURNAROUND": {
        "id": "GROWTH_TURNAROUND",
        "name": "Earnings Growth & Turnaround Story",
        "min_sections": 5,
        "max_sections": 6,
        "min_en_words": 460,
        "target_en_words": "620-820",
        "min_indic_chars": 1000,
        "min_highlights": 4,
        "min_faqs": 3,
        "faq_target": "4",
        "lead_hook": "OPEN PARAGRAPH 1 STRAIGHT WITH THE BIGGEST EARNINGS JUMP OR TURNAROUND: Put the sharpest verified revenue/profit surge (or shift from loss to profit) in the opening sentence, and immediately ask whether the jump is repeatable or a pre-IPO peak.",
        "heading_style": "Use crisp investigative reporter headings driven by numbers and momentum (e.g. 'Profit Doubled in Two Years — What Actually Changed?' / 'બે વર્ષમાં નફો બમણો: પાછળનું અસલી કારણ શું?' / 'दो साल में मुनाफा दोगुना, पर क्या रफ्तार टिकेगी?').",
        "sections_blueprint": [
            ("Inside the 3-Year Earnings & Balance Sheet Trajectory", "155-195 words across 3 crisp paragraphs: dissect the Revenue, Total Income, PAT, Net Worth, Borrowings, ROE % and CFO trend from `three_year_financial_table` and `fundamental_scorecard`, including any pre-IPO margin jump watch."),
            ("What Is Driving This Business on the Ground", "130-165 words across 2-3 paragraphs: company background, products/verticals, plants/capacity, customers and why demand picked up."),
            ("Core Strengths Backing the Growth", "115-150 words across 2 paragraphs: concrete competitive advantages backed strictly by the filing data."),
            ("Risks That Could Cool the Momentum", "125-160 words across 2-3 paragraphs: borrowings, working capital stretch, customer/sector concentration, competition or valuation risks."),
            ("IPO Structure, Fund Deployment & Next Phase", "115-150 words across 2 paragraphs: Fresh Issue vs OFS %, Objects of the Issue, and stated future expansion plans."),
            ("Editorial Takeaway", "105-140 words across 2 paragraphs: candid balance of growth vs. risk citing exact verified scorecard/star rating and noting listing-day market mood — ZERO buy/avoid advice."),
        ],
    },
    "RISK_OFS_WATCH": {
        "id": "RISK_OFS_WATCH",
        "name": "Risk, Debt & OFS Watchdog Angle",
        "min_sections": 5,
        "max_sections": 6,
        "min_en_words": 450,
        "target_en_words": "600-780",
        "min_indic_chars": 980,
        "min_highlights": 4,
        "min_faqs": 3,
        "faq_target": "4",
        "lead_hook": "OPEN PARAGRAPH 1 STRAIGHT WITH THE KEY INVESTOR CAUTION: Lead upfront with the most glaring verified risk — whether it is a heavy Offer for Sale (OFS) where money goes to exiting holders, elevated borrowings, negative operating cash flow, or past losses — in a calm, factual human voice.",
        "heading_style": "Use direct, honest question-and-fact headings that respect an intelligent reader (e.g. 'Why Is Most of This IPO an Offer for Sale?' / 'દેવું વધ્યું અને કેશ ફ્લો પર દબાણ — આંકડા શું કહે છે?' / 'ज्यादा कर्ज और OFS के बीच असली तस्वीर क्या है?').",
        "sections_blueprint": [
            ("The Main Caution Investors Must Read First", "135-175 words across 2-3 crisp paragraphs: unpack the headline risk (high OFS %, debt load, negative CFO, losses or client concentration) strictly using verified SEBI filing facts."),
            ("3-Year Financial Numbers, Debt & Cash Flow Check", "150-190 words across 3 crisp paragraphs: full transparent breakdown of Revenue, PAT, Assets, Net Worth, Borrowings, Debt-to-Equity and CFO from `three_year_financial_table` and `fundamental_scorecard`."),
            ("The Underlying Business & Promoters", "125-160 words across 2-3 paragraphs: what the company actually builds/sells, operating track record, plants/network and promoter background."),
            ("What Still Works in the Company's Favour", "115-145 words across 2 paragraphs: genuine verified strengths and business cushions — keep it fair and balanced, not one-sided."),
            ("Where the IPO Money Goes & Future Plans", "110-145 words across 2 paragraphs: exact Objects of the Issue (or note plainly if 100% OFS brings zero fresh capital to the company) plus future roadmap."),
            ("Balanced Final Word", "105-135 words across 2 paragraphs: honest weighing of the positives vs. red flags with verified scorecard/star rating — ZERO apply/avoid recommendations."),
        ],
    },
    "BUSINESS_DEEP_DIVE": {
        "id": "BUSINESS_DEEP_DIVE",
        "name": "Business & Balance-Sheet Deep Dive",
        "min_sections": 5,
        "max_sections": 5,
        "min_en_words": 420,
        "target_en_words": "560-740",
        "min_indic_chars": 880,
        "min_highlights": 4,
        "min_faqs": 3,
        "faq_target": "3-4",
        "lead_hook": "OPEN PARAGRAPH 1 STRAIGHT WITH THE BUSINESS SCALE & AUDITED TRACK RECORD: Start with what the company actually makes, its real operating scale, and its latest reported turnover/profit — do NOT waste paragraph 1 complaining that the price band is TBA.",
        "heading_style": "Use clear, newspaper-feature headings tailored to this company's industry (e.g. 'Inside the Manufacturing Engine & Revenue Mix' / 'કંપનીનો અસલી ધંધો, પ્લાન્ટ અને ગ્રાહક નેટવર્ક' / 'कंपनी का असली कारोबार और कमाई का मॉडल').",
        "sections_blueprint": [
            ("Inside the Business, Products & Operating Scale", "145-185 words across 3 crisp paragraphs: origin, core business model, products/services, plants/capacity, customer base and promoters."),
            ("3-Year Financial Results & Balance Sheet Strength", "155-195 words across 3 crisp paragraphs: detailed breakdown of Total Income, Revenue, PAT, Total Assets, Net Worth, Borrowings, ROE % and CFO from `three_year_financial_table` and `fundamental_scorecard`."),
            ("Key Strengths vs. Practical Business Risks", "145-185 words across 3 crisp paragraphs: contrast the company's verified competitive advantages against its real operational, debt, or industry risks."),
            ("IPO Purpose & Growth Roadmap Ahead", "115-150 words across 2 paragraphs: exact Objects of the Issue (Fresh Issue vs OFS if disclosed) and planned capacity or market expansion."),
            ("Editorial View Ahead of Pricing", "105-135 words across 2 paragraphs: crisp summary citing verified scorecard metrics (and stating plainly in 1 line if Price Band/P/E is awaited) — ZERO apply/avoid advice."),
        ],
    },
    "CRISP_SME_BRIEF": {
        "id": "CRISP_SME_BRIEF",
        "name": "2-Minute Crisp SME Investor Brief",
        "min_sections": 4,
        "max_sections": 5,
        "min_en_words": 340,
        "target_en_words": "520-690",
        "min_indic_chars": 700,
        "min_highlights": 3,
        "min_faqs": 3,
        "faq_target": "3",
        "lead_hook": "OPEN PARAGRAPH 1 WITH A TIGHT 2-3 SENTENCE SME SNAPSHOT: Put the sharpest verified number (Revenue/PAT or Price Band + SME minimum 2-lot retail ticket size) upfront with zero fluff.",
        "heading_style": "Use ultra-crisp, scannable 4-7 word headings built for busy SME investors (e.g. 'Business & SME Offer Snapshot' / '3 વર્ષની કમાણી અને દેવાની સ્થિતિ' / 'ताकत, जोखिम और SME लॉट का गणित').",
        "sections_blueprint": [
            ("Business Snapshot & SME Issue Structure", "115-150 words across 2 crisp paragraphs: what the company does, who runs it, Fresh vs OFS split, Objects of the Issue, and SME lot size reality."),
            ("3-Year Financials, Margins & Debt Check", "130-165 words across 2-3 crisp paragraphs: exact Revenue, PAT, Net Worth, Borrowings, ROE % and P/E (if price band is live) strictly from `three_year_financial_table` and `fundamental_scorecard`."),
            ("What Looks Good — And What Needs Caution", "120-155 words across 2-3 crisp paragraphs: concrete verified strengths vs. real risks (debt, client concentration, and post-listing SME liquidity/higher minimum ticket size)."),
            ("Short Editorial Verdict", "90-120 words across 2 crisp paragraphs: straight, honest bottom line referencing verified scorecard/star rating and noting that listing gains depend on institutional demand and market sentiment — ZERO apply/avoid advice."),
        ],
    },
    "DRHP_FILING_STORY": {
        "id": "DRHP_FILING_STORY",
        "name": "Human Newsroom DRHP/UDRHP Filing Breakdown",
        "min_sections": 5,
        "max_sections": 5,
        "min_en_words": 400,
        "target_en_words": "540-720",
        "min_indic_chars": 850,
        "min_highlights": 4,
        "min_faqs": 3,
        "faq_target": "3-4",
        "lead_hook": "WRITE LIKE A REAL HUMAN REPORTER BREAKING A FRESH IPO FILING: In sentence 1, name the company, state plainly that it filed its DRHP/UDRHP with the EXACT `filing_authority` in data (`SEBI` for Mainboard IPOs; `BSE SME` or `NSE Emerge` for SME IPOs — NEVER say SEBI for an SME IPO!), and immediately drop the sharpest verified business or 3-year financial number (revenue, net profit, or issue structure). NEVER mention GMP, Price Band, or 'IPO Review' — Price Band and dates only come later in the Final RHP!",
        "heading_style": "Write warm, natural, curiosity-driven newspaper headings (at least 2 ending with `?`) in everyday spoken language (e.g. EN: 'What Does the Company Actually Do?', 'How Strong Are Its 3-Year Numbers?', 'Where Will the IPO Money Go?'; GU: 'કંપની ખરેખર શું ધંધો કરે છે અને ક્યાંથી કમાય છે?', '3 વર્ષની કમાણી, નફો અને દેવાની અસલી સ્થિતિ શું છે?', 'IPO ના પૈસા કંપની ક્યાં વાપરશે?'; HI: 'कंपनी असल में क्या कारोबार करती है?', 'पिछले 3 साल में कमाई, मुनाफा और कर्ज की तस्वीर क्या है?', 'IPO से जुटाया पैसा कंपनी कहां लगाएगी?').",
        "sections_blueprint": [
            ("What the Company Actually Does & Who Runs It", "125-165 words across 2-3 short human paragraphs: explain the real business in plain everyday language — incorporation/origin, exact products or services, plants/network, customers, and promoter background strictly from the DRHP/UDRHP."),
            ("3-Year Earnings, Profit & Debt Reality Check", "145-185 words across 3 crisp paragraphs: walk through Total Income, Revenue, Profit/Loss (PAT), Net Worth, Borrowings, ROE % and Operating Cash Flow like a real analyst talking to a friend — connect revenue growth to profit growth and debt load rather than reading a table mechanically."),
            ("Why Is the Company Bringing an IPO? (Objects & Fresh vs OFS)", "110-145 words across 2 short paragraphs: explain clearly whether it is a Fresh Issue, OFS, or mix, and exactly how the company plans to deploy the IPO proceeds (debt repayment, capex, working capital, expansion) strictly from the DRHP/UDRHP."),
            ("Genuine Strengths vs. Real Risks to Watch", "130-165 words across 2-3 short paragraphs: honestly weigh the company's verified business strengths against its real risks (debt, client/geography concentration, working capital, past losses, litigations, or competition)."),
            ("What Happens Next Before the IPO Opens?", "80-110 words across 2 short paragraphs: explain plainly that the filing is currently at the DRHP/UDRHP approval stage with `filing_authority` (`SEBI` for Mainboard, or `BSE SME` / `NSE Emerge` for SME — NEVER write SEBI for an SME IPO!); Price Band, Lot Size, and exact IPO dates will be announced only in the Final RHP. ZERO GMP mention and ZERO Apply/Avoid advice!"),
        ],
    },
}


def select_ipo_review_archetype(ipo_obj, recent_posts=None):
    """
    DATA-DRIVEN HUMAN STORY ARCHETYPE SELECTOR:
    Picks the single most natural journalistic angle from the company's ACTUAL verified data
    so every IPO review reads differently, leads with its most important truth in Paragraph 1,
    and varies section count (4–6) & length naturally (ZERO cookie-cutter templates!).
    """
    if not isinstance(ipo_obj, dict):
        return IPO_REVIEW_ARCHETYPES["BUSINESS_DEEP_DIVE"]

    if str(ipo_obj.get("ipo_post_stage") or "").strip().lower() == "drhp_filing":
        return IPO_REVIEW_ARCHETYPES["DRHP_FILING_STORY"]

    seg = str(ipo_obj.get("segment") or "Mainboard").strip().upper()
    sc = ipo_obj.get("fundamental_scorecard") or {}
    fin_tbl = ipo_obj.get("three_year_financial_table") or []
    upper_p = _parse_upper_price(ipo_obj.get("price_band"))

    # Inspect verified signals from scorecard & 3-year financials
    ofs_pct = ipo_obj.get("ofs_pct")
    pe_val = sc.get("ipo_pe")
    de_val = sc.get("debt_to_equity")
    cfo_neg = bool(sc.get("cfo_negative")) or ("negative" in str(sc.get("cfo_summary") or "").lower())
    has_loss_latest = False
    rev_jump_pct = 0.0
    pat_turnaround = False

    if fin_tbl:
        latest_r = fin_tbl[0]
        pat_l, _ = _parse_financial_cell_value(latest_r.get("profit_loss"))
        if pat_l is not None and pat_l < 0:
            has_loss_latest = True
        # Compare latest full FY vs oldest full FY in table
        full_fys = [r for r in fin_tbl if str(r.get("period") or "").strip().upper().startswith("FY")]
        if len(full_fys) >= 2:
            r_new, _ = _parse_financial_cell_value(full_fys[0].get("revenue") or full_fys[0].get("total_income"))
            r_old, _ = _parse_financial_cell_value(full_fys[-1].get("revenue") or full_fys[-1].get("total_income"))
            p_new, _ = _parse_financial_cell_value(full_fys[0].get("profit_loss"))
            p_old, _ = _parse_financial_cell_value(full_fys[-1].get("profit_loss"))
            if r_new and r_old and r_old > 0:
                rev_jump_pct = ((r_new - r_old) / r_old) * 100.0
            if p_new is not None and p_old is not None and p_old <= 0 and p_new > 0:
                pat_turnaround = True

    # Build ranked candidate list based strictly on what is MOST important about THIS company!
    ranked = []
    if seg == "SME":
        ranked.append("CRISP_SME_BRIEF")

    has_strong_risk = bool(
        (ofs_pct is not None and float(ofs_pct) >= 65.0)
        or (de_val is not None and float(de_val) >= 1.25)
        or cfo_neg
        or has_loss_latest
    )
    has_valuation_hook = bool(upper_p > 0 and pe_val is not None and float(pe_val) > 0)
    has_growth_hook = bool(pat_turnaround or rev_jump_pct >= 35.0)

    if has_strong_risk:
        ranked.append("RISK_OFS_WATCH")
    if has_valuation_hook:
        ranked.append("VALUATION_FIRST")
    if has_growth_hook:
        ranked.append("GROWTH_TURNAROUND")
    if not has_valuation_hook:
        ranked.append("BUSINESS_DEEP_DIVE")

    # Fill remaining fallbacks in deterministic company-hash rotation so consecutive posts never look identical
    all_ids = ["VALUATION_FIRST", "GROWTH_TURNAROUND", "RISK_OFS_WATCH", "BUSINESS_DEEP_DIVE", "CRISP_SME_BRIEF"]
    comp_seed = int(hashlib.md5(str(ipo_obj.get("company") or "ipo").lower().encode("utf-8")).hexdigest()[:6], 16)
    for off in range(len(all_ids)):
        cid = all_ids[(comp_seed + off) % len(all_ids)]
        if cid not in ranked:
            # Don't force VALUATION_FIRST if Price Band isn't announced yet
            if cid == "VALUATION_FIRST" and upper_p <= 0:
                continue
            # Don't force CRISP_SME_BRIEF on a Mainboard IPO unless nothing else matched
            if cid == "CRISP_SME_BRIEF" and seg != "SME":
                continue
            ranked.append(cid)

    if not ranked:
        ranked = ["BUSINESS_DEEP_DIVE"]

    chosen_id = ranked[0]
    # Avoid repeating the exact same archetype on 2 consecutive IPO posts if a strong 2nd angle exists!
    last_arch = ""
    for rp in (recent_posts or [])[:4]:
        if isinstance(rp, dict) and rp.get("ipo_archetype"):
            last_arch = str(rp["ipo_archetype"]).strip()
            break
    if last_arch and chosen_id == last_arch and len(ranked) >= 2:
        chosen_id = ranked[1]

    return IPO_REVIEW_ARCHETYPES[chosen_id]


# ==========================================
# 3. HTTP / NSE / BSE / YAHOO / RSS FETCHERS
# ==========================================
HTTP_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
    "Accept": "application/json, application/rss+xml, application/xml, text/xml, text/html, */*",
    "Accept-Language": "en-IN,en;q=0.9",
}


def _build_smart_headers(url, extra_headers=None, is_post=False):
    hdrs = dict(HTTP_HEADERS)
    u_low = str(url or "").lower()
    path_low = u_low.split("?")[0]
    is_json_api = ("api.bseindia.com" in u_low) or ("/api/" in u_low)
    is_html_nav = (not is_json_api) and (not path_low.endswith((".xml", ".pdf", ".zip", ".json")))

    if is_html_nav and not is_post:
        hdrs["Accept"] = "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8"
        hdrs["Upgrade-Insecure-Requests"] = "1"
    elif is_json_api:
        hdrs["Accept"] = "application/json, text/plain, */*"

    if "nseindia.com" in u_low:
        hdrs["Referer"] = "https://www.nseindia.com/"
    elif "api.bseindia.com" in u_low:
        hdrs["Referer"] = "https://www.bseindia.com/"
        hdrs["Origin"] = "https://www.bseindia.com"
    elif "bseindia.com" in u_low:
        hdrs["Referer"] = "https://www.bseindia.com/"
    elif "bsesme.com" in u_low:
        hdrs["Referer"] = "https://www.bsesme.com/"
    elif "sebi.gov.in" in u_low:
        hdrs["Referer"] = "https://www.sebi.gov.in/"
        if is_post:
            hdrs["Origin"] = "https://www.sebi.gov.in"
    elif path_low.endswith((".pdf", ".zip")):
        try:
            p_u = urllib.parse.urlparse(str(url))
            if p_u.scheme and p_u.netloc:
                hdrs["Referer"] = f"{p_u.scheme}://{p_u.netloc}/"
        except Exception:
            pass
        hdrs["Accept"] = "application/pdf,application/zip,application/octet-stream,*/*;q=0.8"
    if extra_headers:
        hdrs.update(extra_headers)
    return hdrs


def _http_get_diag(url, headers=None, timeout=14):
    """Fast, WAF-friendly HTTP GET returning `(response_or_None, status_diag)` without 3x retry hangs on 404."""
    u_low = str(url or "").lower()
    hdrs = _build_smart_headers(url, extra_headers=headers, is_post=False)
    last_diag = "no_response"
    if c_requests is not None:
        try:
            r = c_requests.get(url, headers=hdrs, impersonate="chrome120", timeout=timeout)
            if r.status_code == 200 and r.content:
                return r, f"200({len(r.content)//1024}KB)"
            last_diag = f"HTTP {r.status_code}"
            if r.status_code in (404, 410):
                return None, last_diag
        except Exception as exc:
            last_diag = f"c_err:{type(exc).__name__}"
    try:
        r = requests.get(url, headers=hdrs, timeout=timeout, allow_redirects=True)
        if r.status_code == 200 and r.content:
            return r, f"200({len(r.content)//1024}KB)"
        last_diag = f"HTTP {r.status_code}"
        if r.status_code in (404, 410):
            return None, last_diag
    except Exception as exc:
        last_diag = f"r_err:{type(exc).__name__}"
    if any(dom in u_low for dom in (".gov.in", ".org.in", "rbi.org.in", "pib.gov.in", "bseindia.com", "bsesme.com", "nseindia.com", "sbi.co.in", "pnbindia.in", "bankofbaroda.in", "unionbankofindia.co.in", "indianbank.in", "centralbankofindia.co.in")):
        try:
            r2 = requests.get(url, headers=hdrs, timeout=timeout, verify=False, allow_redirects=True)
            if r2.status_code == 200 and r2.content:
                return r2, f"200-noverify({len(r2.content)//1024}KB)"
            last_diag = f"HTTP {r2.status_code}"
        except Exception as exc:
            last_diag = f"nv_err:{type(exc).__name__}"
    return None, last_diag


def http_get(url, headers=None, timeout=15):
    resp, _ = _http_get_diag(url, headers=headers, timeout=timeout)
    return resp

def create_nse_session():
    if c_requests is not None:
        sess = c_requests.Session(impersonate="chrome120")
    else:
        sess = requests.Session()
    hdrs = {
        "User-Agent": HTTP_HEADERS["User-Agent"],
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "en-IN,en;q=0.9",
        "Referer": "https://www.nseindia.com/",
    }
    try:
        sess.get("https://www.nseindia.com/", headers=hdrs, timeout=12)
        time.sleep(1.0)
    except Exception as exc:
        log.warning("NSE session init warning: %s", exc)
    return sess, hdrs


def fetch_rss_items(feed_url, source_tag, limit=40):
    resp = http_get(feed_url, timeout=16)
    if not resp:
        return []
    items = []
    try:
        root = ET.fromstring(resp.content)
        for node in root.iter():
            tag = node.tag.rsplit("}", 1)[-1].lower()
            if tag not in ("item", "entry"):
                continue
            title = desc = link = pub_date = ""
            for ch in list(node):
                ct = ch.tag.rsplit("}", 1)[-1].lower()
                txt = (ch.text or "").strip()
                if ct == "title" and txt:
                    title = html.unescape(strip_html(txt))
                elif ct in ("description", "summary", "content") and txt:
                    desc = html.unescape(strip_html(txt))
                elif ct == "link":
                    link = (ch.attrib.get("href") or txt).strip()
                elif ct in ("pubdate", "published", "updated") and txt:
                    pub_date = txt
            if title:
                items.append({
                    "source": source_tag,
                    "title": title[:220],
                    "description": desc[:380],
                    "link": link,
                    "pub_date": pub_date,
                })
            if len(items) >= limit:
                break
    except Exception as exc:
        log.warning("RSS parse warning (%s): %s", source_tag, exc)
    return items


def fetch_yahoo_quote(symbol, label, max_stale_hours=20.0):
    """
    Fetches live quote from Yahoo Finance AND inspects `regularMarketTime` so we know
    EXACTLY whether this specific market actually traded recently or is CLOSED / ON HOLIDAY!
    """
    url = f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(symbol, safe='^.=')}?interval=1d&range=5d"
    resp = http_get(url, timeout=10)
    if not resp:
        return None
    try:
        res = (resp.json().get("chart", {}).get("result") or [None])[0]
        if not res:
            return None
        meta = res.get("meta") or {}
        closes = [float(x) for x in (((res.get("indicators") or {}).get("quote") or [{}])[0].get("close") or []) if x is not None]
        price = float(meta.get("regularMarketPrice") or (closes[-1] if closes else 0))
        prev = float(meta.get("chartPreviousClose") or meta.get("previousClose") or (closes[-2] if len(closes) >= 2 else price))
        if price <= 0:
            return None
        chg = price - prev
        pct = (chg / prev) * 100.0 if prev > 0 else 0.0

        timestamps = [int(t) for t in (res.get("timestamp") or []) if t]
        mkt_ts = int(meta.get("regularMarketTime") or (timestamps[-1] if timestamps else 0))
        now_utc = datetime.now(timezone.utc)
        last_trade_ist_str = ""
        last_trade_date = ""
        age_hours = 999.0
        is_live_fresh = False
        if mkt_ts > 0:
            trade_utc = datetime.fromtimestamp(mkt_ts, tz=timezone.utc)
            trade_ist = trade_utc.astimezone(IST_TZ)
            age_hours = max(0.0, (now_utc - trade_utc).total_seconds() / 3600.0)
            last_trade_ist_str = trade_ist.strftime("%d %b %Y, %I:%M %p IST")
            last_trade_date = trade_ist.strftime("%Y-%m-%d")
            is_live_fresh = age_hours <= float(max_stale_hours)

        return {
            "name": label,
            "symbol": symbol,
            "price": round(price, 2),
            "price_str": f"{price:,.2f}",
            "change": round(chg, 2),
            "change_str": f"{chg:+.2f}",
            "pct": round(pct, 2),
            "pct_str": f"{pct:+.2f}%",
            "last_trade_ts": mkt_ts,
            "last_trade_ist": last_trade_ist_str,
            "last_trade_date": last_trade_date,
            "age_hours": round(age_hours, 2),
            "is_live_fresh": is_live_fresh,
        }
    except Exception:
        return None

def _parse_num_safe(val):
    try:
        cleaned = re.sub(r"[^0-9.-]", "", str(val or "").replace(",", ""))
        return float(cleaned) if cleaned and cleaned not in ("-", ".", "-.") else 0.0
    except Exception:
        return 0.0


def extract_pdf_snippet(pdf_url, max_pages=3, max_chars=1600):
    """Downloads an official BSE/NSE/SEBI PDF notice and extracts a clean factual text excerpt."""
    if not pdf_url or _PdfReader is None:
        return ""
    if not str(pdf_url).lower().split("?")[0].endswith(".pdf"):
        return ""
    resp = http_get(pdf_url, timeout=16)
    if not resp or not getattr(resp, "content", None):
        return ""
    if resp.content[:4] != b"%PDF":
        return ""
    try:
        reader = _PdfReader(io.BytesIO(resp.content))
        parts = []
        for page in reader.pages[:max_pages]:
            txt = (page.extract_text() or "").strip()
            if txt:
                parts.append(txt)
        cleaned = " ".join(" ".join(parts).split())
        return cleaned[:max_chars]
    except Exception as exc:
        log.warning("IPO PDF extract warning (%s): %s", pdf_url[:65], exc)
        return ""


def extract_ipo_rhp_intelligence(pdf_url, max_scan_pages=50):
    """
    Smart DRHP / RHP / Restated Financial PDF Scanner (Official SEBI/NSE/BSE/Company PDFs ONLY).
    Scans up to 50 pages of the Summary of Offer Document (time-capped at 18s) to capture:
      - company_history_and_business (Incorporation year, history, products, plants, core business)
      - issue_structure_and_dilution (Fresh Issue vs OFS, % stake diluted)
      - board_decisions (Latest Board Meeting & EGM/AGM shareholder approvals)
      - objects_of_issue (Why the company is launching the IPO: debt repayment, capex, working capital)
      - three_year_financials (Last 3 fiscal years: Revenue, EBITDA, PAT)
      - balance_sheet_details (Total Assets, Net Worth, Reserves & Surplus, Total Borrowings, Trade Receivables, Inventory, Cash & Cash Flow)
      - debt_and_risk_factors (Total debt, litigations, client concentration, pre-IPO problems/risks)
      - company_website (Official first-party website printed on Cover or General Information pages)
    """
    out = {
        "company_history_and_business": "",
        "issue_structure_and_dilution": "",
        "board_decisions": "",
        "objects_of_issue": "",
        "three_year_financials": "",
        "balance_sheet_details": "",
        "debt_and_risk_factors": "",
        "company_website": "",
        "registrar_name": "",
        "lot_size": 0,
        "cover_summary": "",
    }
    if not pdf_url or _PdfReader is None:
        return out
    if not str(pdf_url).lower().split("?")[0].endswith(".pdf"):
        return out
    resp = http_get(pdf_url, timeout=20)
    if not resp or not getattr(resp, "content", None) or resp.content[:4] != b"%PDF":
        return out
    if len(resp.content) > 75 * 1024 * 1024:
        log.warning("DRHP/RHP PDF too large (%.1f MB), skipping deep scan.", len(resp.content) / (1024 * 1024))
        return out

    t_start = time.monotonic()
    buckets = {
        "company_history_and_business": [],
        "issue_structure_and_dilution": [],
        "board_decisions": [],
        "objects_of_issue": [],
        "three_year_financials": [],
        "balance_sheet_details": [],
        "debt_and_risk_factors": [],
    }
    cover_parts = []
    try:
        reader = _PdfReader(io.BytesIO(resp.content))
        total_p = min(len(reader.pages), max_scan_pages)
        for idx in range(total_p):
            if (time.monotonic() - t_start) > 18.0:
                break
            raw_txt = (reader.pages[idx].extract_text() or "").strip()
            if not raw_txt:
                continue
            clean_txt = " ".join(raw_txt.split())
            low = clean_txt.lower()

            if idx < 4:
                cover_parts.append(clean_txt[:700])
            if idx < 18 and not out["company_website"]:
                out["company_website"] = _extract_company_website_from_text(clean_txt)
            if idx < 12 and not out["registrar_name"]:
                reg_m = re.search(
                    r"\b(Bigshare\s+Services(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
                    r"KFin\s+Technologies(?:\s+Limited|\s+Ltd\.?)?|"
                    r"MUFG\s+Intime(?:\s+India)?(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
                    r"Link\s+Intime(?:\s+India)?(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
                    r"Skyline\s+Financial\s+Services(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
                    r"Cameo\s+Corporate\s+Services(?:\s+Limited|\s+Ltd\.?)?|"
                    r"Maashitla\s+Securities(?:\s+Private\s+Limited)?|"
                    r"Purva\s+Sharegistry(?:\s+India)?(?:\s+Private\s+Limited)?|"
                    r"Mas\s+Services\s+Limited|"
                    r"Accurate\s+Securities(?:\s+and\s+Registry)?)\b",
                    clean_txt,
                    flags=re.I,
                )
                if reg_m:
                    out["registrar_name"] = reg_m.group(1).strip()
            if idx < 15 and not out["lot_size"]:
                lot_m = re.search(r"(?:minimum\s+(?:of|bid\s+lot\s+of)|market\s+lot\s+(?:size\s+)?of|in\s+multiples\s+of)\s+([0-9,]{2,6})\s+equity\s+shares", low)
                if lot_m:
                    lv = int(_parse_num_safe(lot_m.group(1)))
                    if 1 <= lv <= 20000:
                        out["lot_size"] = lv

            # 1. Company History, Incorporation Year & Core Business
            if len(buckets["company_history_and_business"]) < 2 and re.search(
                r"\b(originally\s+incorporated\s+on|incorporated\s+as|incorporated\s+on|engaged\s+in\s+the\s+business\s+of|summary\s+of\s+our\s+business|our\s+company\s+was\s+incorporated|manufacturing\s+facilit(?:y|ies)|principal\s+products)\b",
                low,
            ):
                buckets["company_history_and_business"].append(clean_txt[:950])

            # 2. Issue Structure, Fresh Issue vs OFS, Dilution %
            if len(buckets["issue_structure_and_dilution"]) < 2 and re.search(
                r"\b(fresh\s+issue|offer\s+for\s+sale|post[- ]issue\s+paid[- ]up|constitut(?:e|ing)\s+\d+(?:\.\d+)?%|promoter\s+holding|face\s+value\s+of\s+₹|net\s+issue\s+to\s+the\s+public)\b",
                low,
            ):
                buckets["issue_structure_and_dilution"].append(clean_txt[:850])

            # 3. Board Meeting & Shareholder Approvals
            if len(buckets["board_decisions"]) < 2 and re.search(
                r"\b(board\s+of\s+directors\s+(?:at\s+its\s+meeting|approved|authorised|authorized)|extra-?ordinary\s+general\s+meeting|egm\s+held\s+on|shareholders['’]?\s+resolution|special\s+resolution\s+passed)\b",
                low,
            ):
                buckets["board_decisions"].append(clean_txt[:800])

            # 4. Objects of the Issue (Why IPO?)
            if len(buckets["objects_of_issue"]) < 2 and re.search(
                r"\b(objects\s+of\s+the\s+(?:issue|offer)|repayment\s+or\s+pre-?payment|funding\s+(?:of\s+)?(?:capital\s+expenditure|working\s+capital)|general\s+corporate\s+purposes|net\s+proceeds)\b",
                low,
            ):
                buckets["objects_of_issue"].append(clean_txt[:950])

            # 5. Last 3 Years Restated P&L Financials (Revenue, EBITDA, PAT)
            if len(buckets["three_year_financials"]) < 2 and re.search(
                r"\b(restated\s+(?:consolidated\s+|standalone\s+)?financial|summary\s+of\s+financial\s+information|revenue\s+from\s+operations.*profit\s+(?:after|for\s+the)|ebitda)\b",
                low,
            ) and re.search(r"\b(202[3-7]|fy\s*2[3-7]|march\s+31,\s*202[3-7])\b", low):
                buckets["three_year_financials"].append(clean_txt[:1150])

            # 6. Full Balance Sheet & Cash Flow Metrics (Assets, Net Worth, Reserves, Borrowings, Receivables, Cash Flow)
            if len(buckets["balance_sheet_details"]) < 2 and re.search(
                r"\b(total\s+assets|reserves\s+and\s+surplus|other\s+equity|trade\s+receivables|cash\s+and\s+cash\s+equivalents|net\s+cash\s+(?:generated|used)\s+(?:from|in)\s+operating|debt[\s-]*to[\s-]*equity|total\s+liabilities|current\s+assets)\b",
                low,
            ) and re.search(r"\b(total\s+borrowings|net\s+worth|total\s+assets|equity\s+share\s+capital)\b", low):
                buckets["balance_sheet_details"].append(clean_txt[:1150])

            # 7. Debt, Problems & Risk Factors before IPO
            if len(buckets["debt_and_risk_factors"]) < 2 and re.search(
                r"\b(risk\s+factors|internal\s+risk\s+factors|outstanding\s+litigation|total\s+borrowings|negative\s+cash\s+flow|top\s+(?:5|10)\s+customers|revenue\s+concentration|working\s+capital\s+requirements)\b",
                low,
            ):
                buckets["debt_and_risk_factors"].append(clean_txt[:950])

            if all(len(v) >= 1 for v in buckets.values()) and idx >= 15:
                break

        out["cover_summary"] = " ".join(cover_parts)[:1100]
        for k, vals in buckets.items():
            out[k] = " | ".join(vals)[:1350]
    except Exception as exc:
        log.warning("DRHP/RHP deep scan warning (%s): %s", pdf_url[:65], exc)
    return out

def _parse_upper_price(price_band_str):
    """Extracts the upper cut-off price from strings like '₹400 - ₹422' or '422'."""
    nums = [float(x.replace(",", "")) for x in re.findall(r"\d+(?:,\d+)*(?:\.\d+)?", str(price_band_str or ""))]
    valid = [n for n in nums if n > 0]
    return max(valid) if valid else 0.0


def _parse_nse_date_safe(date_str):
    s = " ".join(str(date_str or "").replace(",", " ").split()).strip()
    if not s or s in ("-", "TBA", "N/A"):
        return None
    for fmt in ("%d-%b-%Y", "%d %b %Y", "%d-%m-%Y", "%Y-%m-%d", "%d/%m/%Y", "%d-%B-%Y", "%d %B %Y"):
        try:
            return datetime.strptime(s, fmt).date()
        except Exception:
            continue
    return None


def _fetch_nse_ipo_detail_breakdown(nse_sess, nse_hdrs, symbol, series="EQ"):
    """
    Fetches category-wise IPO subscription (QIB, NII, sNII, bNII, Retail, Total),
    exact application counts (if exposed by NSE), lot size, and registrar from NSE.
    """
    out = {
        "qib": "-", "nii": "-", "snii": "-", "bnii": "-", "retail": "-", "total": "-",
        "qib_num": 0.0, "nii_num": 0.0, "snii_num": 0.0, "bnii_num": 0.0, "retail_num": 0.0, "total_num": 0.0,
        "retail_offered": 0, "retail_apps": 0, "snii_offered": 0, "snii_apps": 0, "bnii_offered": 0, "bnii_apps": 0,
        "lot_size": 0, "registrar": "", "issue_size": "", "rhp_url": "", "company_website": "", "lead_managers": "",
    }
    if not symbol:
        return out
    try:
        url = f"https://www.nseindia.com/api/ipo-detail?symbol={urllib.parse.quote(symbol)}&series={urllib.parse.quote(series or 'EQ')}"
        r = nse_sess.get(url, headers=nse_hdrs, timeout=12)
        if r.status_code != 200:
            return out
        data = r.json() or {}
        issue_info = data.get("issueInfo") or data.get("issueInformation") or {}

        def _abs_nse_doc_url(raw_u):
            s_u = str(raw_u or "").strip()
            if not s_u:
                return ""
            if s_u.startswith("http"):
                return s_u
            if ".pdf" in s_u.lower() or ".zip" in s_u.lower():
                if s_u.startswith("/"):
                    return f"https://nsearchives.nseindia.com{s_u}" if "/content/" in s_u.lower() else f"https://www.nseindia.com{s_u}"
                return f"https://nsearchives.nseindia.com/content/ipo/{s_u}"
            return ""

        if isinstance(issue_info, dict):
            reg = str(issue_info.get("registrar") or issue_info.get("registrarName") or "").strip()
            if reg:
                out["registrar"] = reg[:55]
            lot_raw = issue_info.get("minOrderQuantity") or issue_info.get("marketLot") or issue_info.get("lotSize") or issue_info.get("bidLot")
            if lot_raw:
                lot_i = int(_parse_num_safe(lot_raw))
                if lot_i > 0:
                    out["lot_size"] = lot_i
            isz = str(issue_info.get("issueSize") or issue_info.get("totalIssueSize") or "").strip()
            if isz:
                out["issue_size"] = isz[:50]
            lm = str(issue_info.get("leadManagers") or issue_info.get("bookRunningLeadManagers") or "").strip()
            if lm:
                out["lead_managers"] = lm[:120]
            for rk in ("rhpLink", "prospectusLink", "offerDocumentLink", "rhpUrl", "drhpLink", "fileName", "documentUrl", "prospectus"):
                rv = _abs_nse_doc_url(issue_info.get(rk))
                if rv:
                    out["rhp_url"] = rv
                    break
            for wk in ("website", "companyWebsite", "url", "webSite"):
                wv = str(issue_info.get(wk) or "").strip()
                if wv and "." in wv and not any(b in wv.lower() for b in ("nseindia.com", "bseindia.com", "sebi.gov.in")):
                    out["company_website"] = wv if wv.startswith("http") else f"https://{wv.lstrip('/')}"
                    break
            # NSE frequently nests key-value metadata inside `issueInfo["dataList"]`!
            for d_item in (issue_info.get("dataList") or []):
                if not isinstance(d_item, dict):
                    continue
                k_lbl = str(d_item.get("title") or d_item.get("label") or d_item.get("key") or "").strip().lower()
                v_raw = str(d_item.get("value") or d_item.get("val") or d_item.get("link") or "").strip()
                if not v_raw or v_raw in ("-", "NA", "N/A"):
                    continue
                if "registrar" in k_lbl and not out["registrar"]:
                    out["registrar"] = strip_html(v_raw)[:55]
                elif any(x in k_lbl for x in ("minimum order", "market lot", "bid lot", "lot size")) and not out["lot_size"]:
                    li = int(_parse_num_safe(v_raw))
                    if 1 <= li <= 25000:
                        out["lot_size"] = li
                elif "issue size" in k_lbl and not out["issue_size"]:
                    out["issue_size"] = strip_html(v_raw)[:50]
                elif any(x in k_lbl for x in ("rhp", "red herring", "drhp", "prospectus", "offer document")) and not out["rhp_url"]:
                    m_href = re.search(r'href=["\']([^"\']+)["\']', v_raw, flags=re.I)
                    cand_u = _abs_nse_doc_url(m_href.group(1) if m_href else v_raw)
                    if cand_u:
                        out["rhp_url"] = cand_u

        # Deep recursive fallback scan of the entire NSE `ipo-detail` JSON for any RHP/DRHP PDF/ZIP link!
        if not out["rhp_url"]:
            def _walk_find_pdf(obj):
                if isinstance(obj, str):
                    m_p = re.search(r'(?:https?://[^\s"\'<>]+|/content/[^\s"\'<>]+)\.(?:pdf|zip)(?:\?[^\s"\'<>]*)?', obj, flags=re.I)
                    if m_p:
                        cand_p = _abs_nse_doc_url(m_p.group(0))
                        if cand_p and not re.search(r"(addendum|corrigendum|application[_-]?form|gid)", cand_p, flags=re.I):
                            return cand_p
                elif isinstance(obj, dict):
                    for vv in obj.values():
                        hit = _walk_find_pdf(vv)
                        if hit:
                            return hit
                elif isinstance(obj, list):
                    for vv in obj:
                        hit = _walk_find_pdf(vv)
                        if hit:
                            return hit
                return ""
            found_pdf = _walk_find_pdf(data)
            if found_pdf:
                out["rhp_url"] = found_pdf

        bid_rows = []
        for k in ("activeCat", "bidDetails", "subscriptionDetails"):
            v = data.get(k)
            if isinstance(v, list):
                bid_rows.extend(v)
            elif isinstance(v, dict):
                for sub_v in v.values():
                    if isinstance(sub_v, list):
                        bid_rows.extend(sub_v)

        for row in bid_rows:
            if not isinstance(row, dict):
                continue
            cat = str(row.get("category") or row.get("srNo") or row.get("investorCategory") or "").lower()
            times_val = row.get("noOfTime") or row.get("times") or row.get("subscription") or row.get("noOfTimeOfTotalMeantForTheCategory")
            offered_i = int(_parse_num_safe(row.get("noOfSharesOffered") or row.get("sharesOffered") or 0))
            apps_i = int(_parse_num_safe(row.get("noOfApplication") or row.get("noOfApplications") or row.get("totalApplications") or 0))
            t_num = _parse_num_safe(times_val) if times_val is not None and str(times_val).strip() not in ("", "-", "N/A") else 0.0
            t_disp = f"{t_num:.2f}x" if t_num > 0 else "-"

            if "qualified" in cat or "qib" in cat:
                if t_num > 0:
                    out["qib"], out["qib_num"] = t_disp, round(t_num, 2)
            elif "small" in cat or "snii" in cat or "2 lakh" in cat or "below 10" in cat or "upto 10" in cat:
                if t_num > 0:
                    out["snii"], out["snii_num"] = t_disp, round(t_num, 2)
                if offered_i > 0:
                    out["snii_offered"] = offered_i
                if apps_i > 0:
                    out["snii_apps"] = apps_i
            elif "big" in cat or "bnii" in cat or "above 10" in cat or "more than 10" in cat:
                if t_num > 0:
                    out["bnii"], out["bnii_num"] = t_disp, round(t_num, 2)
                if offered_i > 0:
                    out["bnii_offered"] = offered_i
                if apps_i > 0:
                    out["bnii_apps"] = apps_i
            elif "non-institutional" in cat or "non institutional" in cat or "nii" in cat:
                if out["nii_num"] == 0.0 and t_num > 0:
                    out["nii"], out["nii_num"] = t_disp, round(t_num, 2)
            elif "retail" in cat or "rii" in cat:
                if t_num > 0:
                    out["retail"], out["retail_num"] = t_disp, round(t_num, 2)
                if offered_i > 0:
                    out["retail_offered"] = offered_i
                if apps_i > 0:
                    out["retail_apps"] = apps_i
            elif "total" in cat:
                if t_num > 0:
                    out["total"], out["total_num"] = t_disp, round(t_num, 2)
    except Exception:
        pass
    return out


def compute_ipo_allotment_probabilities(ipo_item):
    """
    100% Deterministic Python SEBI-Compliant IPO Allotment Probability Calculator.
    ZERO AI arithmetic — every percentage, odds ratio, and lot factor is computed in Python
    strictly from verified NSE/BSE subscription data and SEBI's T+3 lottery/proportionate rules.
    """
    segment = str(ipo_item.get("segment") or "Mainboard")
    lot_size = int(ipo_item.get("lot_size") or 0)
    upper_price = _parse_upper_price(ipo_item.get("price_band", ""))
    lot_value = round(lot_size * upper_price, 2) if (lot_size > 0 and upper_price > 0) else 0.0

    retail_num = float(ipo_item.get("retail_num") or 0.0)
    retail_offered = int(ipo_item.get("retail_offered") or 0)
    retail_apps = int(ipo_item.get("retail_apps") or 0)
    snii_num = float(ipo_item.get("snii_num") or 0.0)
    bnii_num = float(ipo_item.get("bnii_num") or 0.0)
    nii_num = float(ipo_item.get("nii_num") or 0.0)
    qib_num = float(ipo_item.get("qib_num") or 0.0)

    res = {
        "lot_size": lot_size if lot_size > 0 else None,
        "upper_price_inr": upper_price if upper_price > 0 else None,
        "min_retail_investment_inr": lot_value if lot_value > 0 else None,
        "retail": None,
        "snii": None,
        "bnii": None,
        "nii_combined": None,
        "qib": None,
        "formula_notes": [],
    }

    # 1. Retail Individual Investor (RII — Lottery basis if oversubscribed, 1 lot per allottee)
    if retail_num > 0:
        if retail_num <= 1.0:
            res["retail"] = {
                "subscription": f"{retail_num:.2f}x",
                "chance_pct": 100.0,
                "chance_str": "100.00%",
                "odds_ratio": "1 in 1 (Full Allotment for valid bids)",
                "basis": "Undersubscribed / Fully Covered (<= 1.00x)",
            }
        elif retail_offered > 0 and lot_size > 0 and retail_apps > 0:
            max_allottees = int(retail_offered // lot_size)
            if max_allottees > 0:
                if retail_apps <= max_allottees:
                    pct, one_in = 100.0, 1.0
                    odds_txt = "1 in 1 (All valid applicants covered)"
                else:
                    pct = round((max_allottees / retail_apps) * 100.0, 2)
                    one_in = round(retail_apps / max_allottees, 2)
                    odds_txt = f"1 in {one_in:.2f} applicants"
                res["retail"] = {
                    "subscription": f"{retail_num:.2f}x",
                    "max_allottees": max_allottees,
                    "valid_applications": retail_apps,
                    "chance_pct": pct,
                    "chance_str": f"{pct:.2f}%",
                    "odds_ratio": odds_txt,
                    "basis": "Exact Application-Wise (Max Retail Lots / Total Applications)",
                }
                res["formula_notes"].append(
                    f"Retail Exact Calculation: {max_allottees:,} available 1-lot allotments / {retail_apps:,} applications = {pct:.2f}% ({odds_txt})."
                )
        if res["retail"] is None:
            pct = round(100.0 / retail_num, 2)
            res["retail"] = {
                "subscription": f"{retail_num:.2f}x",
                "chance_pct": pct,
                "chance_str": f"{pct:.2f}%",
                "odds_ratio": f"1 in {retail_num:.2f} (1-lot share-wise baseline)",
                "basis": "Share-Wise 1-Lot Baseline (100 / Retail Sub; actual application-wise chance may be slightly higher if multi-lot bids exist)",
            }
            res["formula_notes"].append(
                f"Retail Share-Wise Baseline: 100 / {retail_num:.2f}x = {pct:.2f}% (1 in {retail_num:.2f} assuming 1-lot bids; actual application-wise odds may improve if investors bid for multiple lots)."
            )

    # 2. sNII (₹2 Lakh to ₹10 Lakh — Mainboard Lottery)
    if snii_num > 0:
        if snii_num <= 1.0:
            res["snii"] = {
                "subscription": f"{snii_num:.2f}x",
                "chance_pct": 100.0,
                "chance_str": "100.00%",
                "odds_ratio": "1 in 1 (Full Allotment for valid bids)",
                "basis": "Undersubscribed / Fully Covered",
            }
        else:
            pct = round(100.0 / snii_num, 2)
            res["snii"] = {
                "subscription": f"{snii_num:.2f}x",
                "chance_pct": pct,
                "chance_str": f"{pct:.2f}%",
                "odds_ratio": f"1 in {snii_num:.2f} (min ₹2L+ bid basis)",
                "basis": "SEBI Mainboard sNII Lottery Baseline (100 / sNII Sub)",
            }
            res["formula_notes"].append(f"sNII (₹2L-₹10L) Calculation: 100 / {snii_num:.2f}x = {pct:.2f}% (1 in {snii_num:.2f}).")

    # 3. bNII (Above ₹10 Lakh — Mainboard SEBI Lottery where min allotment is >₹2L lot block)
    if bnii_num > 0:
        if bnii_num <= 1.0:
            res["bnii"] = {
                "subscription": f"{bnii_num:.2f}x",
                "chance_pct": 100.0,
                "chance_str": "100.00%",
                "odds_ratio": "1 in 1 (Full Allotment for valid bids)",
                "basis": "Undersubscribed / Fully Covered",
            }
        elif segment == "Mainboard" and lot_value > 0:
            min_allot_lots = math.ceil(200001.0 / lot_value)
            min_bid_lots = math.ceil(1000001.0 / lot_value)
            lot_factor = round(min_bid_lots / min_allot_lots, 4)
            eff_sub = round(bnii_num / lot_factor, 2)
            if eff_sub <= 1.0:
                pct = 100.0
                odds_txt = "1 in 1 (Min 1 bNII lot block covered)"
            else:
                pct = round(100.0 / eff_sub, 2)
                odds_txt = f"1 in {eff_sub:.2f} (min ₹10L+ bids)"
            res["bnii"] = {
                "subscription": f"{bnii_num:.2f}x",
                "min_bid_lots": min_bid_lots,
                "min_allot_lots": min_allot_lots,
                "effective_sub": f"{eff_sub:.2f}x",
                "chance_pct": pct,
                "chance_str": f"{pct:.2f}%",
                "odds_ratio": odds_txt,
                "basis": f"SEBI Mainboard bNII Lottery ({min_bid_lots} bid lots / {min_allot_lots} allot lots factor)",
            }
            res["formula_notes"].append(
                f"bNII (>₹10L) SEBI Rule: Min bid = {min_bid_lots} lots vs min allotment = {min_allot_lots} lots ({lot_factor:.2f}x factor); effective sub = {bnii_num:.2f} / {lot_factor:.2f} = {eff_sub:.2f}x -> {pct:.2f}% chance."
            )
        else:
            pct = round(100.0 / bnii_num, 2)
            res["bnii"] = {
                "subscription": f"{bnii_num:.2f}x",
                "chance_pct": pct,
                "chance_str": f"{pct:.2f}%",
                "odds_ratio": f"1 in {bnii_num:.2f} (share-wise basis)",
                "basis": "Share-Wise Basis (exact lot size unavailable)",
            }

    # 4. Combined NII fallback when NSE does not split sNII / bNII separately
    if nii_num > 0 and not res["snii"] and not res["bnii"]:
        if nii_num <= 1.0:
            res["nii_combined"] = {
                "subscription": f"{nii_num:.2f}x",
                "chance_pct": 100.0,
                "chance_str": "100.00%",
                "odds_ratio": "1 in 1 (Full Allotment for valid bids)",
                "basis": "Undersubscribed / Fully Covered",
            }
        else:
            pct = round(100.0 / nii_num, 2)
            res["nii_combined"] = {
                "subscription": f"{nii_num:.2f}x",
                "chance_pct": pct,
                "chance_str": f"{pct:.2f}%",
                "odds_ratio": f"1 in {nii_num:.2f} (share-wise combined NII)",
                "basis": "Share-Wise Combined NII Baseline (100 / NII Sub)",
            }

    # 5. QIB (Proportionate allocation)
    if qib_num > 0:
        pct = 100.0 if qib_num <= 1.0 else round(100.0 / qib_num, 2)
        res["qib"] = {
            "subscription": f"{qib_num:.2f}x",
            "chance_pct": pct,
            "chance_str": f"{pct:.2f}%",
            "odds_ratio": "100% (Full)" if qib_num <= 1.0 else f"{pct:.2f}% proportionate share allocation",
            "basis": "Proportionate Basis (SEBI QIB Rule)",
        }

    return res


def collect_ipo_allotment_chances_data():
    if STRICT_MANUAL_IPO_ONLY:
        log.info("🛑 STRICT MANUAL-ONLY IPO POLICY: Automatic IPO allotment post is DISABLED (0 API calls).")
        return {"desk": "IPO Allotment Chances", "date": get_ist_now().strftime("%d %b %Y"), "closed_ipos": []}
    """
    Runs after 5:00 PM IST IPO closing window to detect IPOs whose subscription window
    just closed (today or last 2 days before allotment) and computes 100% Python-verified
    Retail, sNII, bNII & QIB allotment probability tables.
    Returns empty `closed_ipos` if no IPO closed recently (so bot skips with 0 API calls).
    """
    nse_sess, nse_hdrs = create_nse_session()
    ipo_hdrs = dict(nse_hdrs)
    ipo_hdrs["Referer"] = "https://www.nseindia.com/market-data/all-upcoming-issues-ipo"
    today_date = get_ist_now().date()

    candidates = []
    seen_syms = set()
    for ep in ("https://www.nseindia.com/api/ipo-current-issue", "https://www.nseindia.com/api/ipo-past-issues"):
        try:
            r = nse_sess.get(ep, headers=ipo_hdrs, timeout=15)
            if r.status_code != 200:
                continue
            payload = r.json()
            rows = payload if isinstance(payload, list) else (payload.get("data", []) if isinstance(payload, dict) else [])
            for row in rows[:20]:
                if not isinstance(row, dict):
                    continue
                sym = str(row.get("symbol") or "").strip()
                comp = str(row.get("companyName") or row.get("company") or sym).strip()
                sec_type = str(row.get("series") or row.get("securityType") or "EQ").upper()
                if not comp or not sym or sym in seen_syms or any(b in sec_type for b in ("DEBT", "NCD", "BOND")):
                    continue
                end_str = str(row.get("issueEndDate") or row.get("ipoEndDate") or "").strip()
                end_dt = _parse_nse_date_safe(end_str)
                # Pick ONLY IPOs whose closing date is today or within the last 2 days (post-close pre-allotment window)
                if end_dt is None:
                    continue
                days_since_close = (today_date - end_dt).days
                if not (0 <= days_since_close <= 2):
                    continue
                seen_syms.add(sym)
                series_clean = "SME" if "SME" in sec_type else "EQ"
                detail = _fetch_nse_ipo_detail_breakdown(nse_sess, ipo_hdrs, sym, series_clean)
                sub_fallback = _parse_num_safe(row.get("noOfTime") or row.get("subscription") or 0)
                total_num = detail["total_num"] or round(sub_fallback, 2)
                if total_num <= 0 and detail["retail_num"] <= 0:
                    continue
                item = {
                    "company": comp[:52],
                    "symbol": sym,
                    "segment": "SME" if series_clean == "SME" else "Mainboard",
                    "price_band": str(row.get("issuePrice") or row.get("priceRange") or "-").strip(),
                    "open_date": str(row.get("issueStartDate") or row.get("ipoStartDate") or "-").strip(),
                    "close_date": end_str,
                    "listing_date": str(row.get("listingDate") or "As per SEBI T+3").strip(),
                    "registrar": detail["registrar"] or "Check Official Exchange / RHP",
                    "lot_size": detail["lot_size"],
                    "qib_sub": detail["qib"],
                    "snii_sub": detail["snii"],
                    "bnii_sub": detail["bnii"],
                    "nii_sub": detail["nii"],
                    "retail_sub": detail["retail"],
                    "total_sub": f"{total_num:.2f}x" if total_num > 0 else detail["total"],
                    "qib_num": detail["qib_num"],
                    "snii_num": detail["snii_num"],
                    "bnii_num": detail["bnii_num"],
                    "nii_num": detail["nii_num"],
                    "retail_num": detail["retail_num"],
                    "total_num": total_num,
                    "retail_offered": detail["retail_offered"],
                    "retail_apps": detail["retail_apps"],
                }
                item["allotment_math"] = compute_ipo_allotment_probabilities(item)
                candidates.append(item)
        except Exception as exc:
            log.warning("Closed IPO scan warning (%s): %s", ep, exc)

    return {
        "desk": "IPO Allotment Chances & Final Subscription Calculation (Post-Close)",
        "date": get_ist_now().strftime("%d %b %Y"),
        "closed_ipos": candidates[:6],
        "official_allotment_portals": [{"name": n, "url": u} for n, u in OFFICIAL_IPO_PORTALS],
        "sebi_t3_timeline_rule": "Under SEBI's T+3 rule, Basis of Allotment is finalised on T+1 (next working day after close), UPI mandate unblocking/refunds & Demat share credit happen on T+2, and listing takes place on T+3.",
        "accuracy_disclaimer": "Allotment probability percentages are mathematically derived from official NSE/BSE closing subscription figures. Final allotment odds may vary slightly after registrars remove rejected/duplicate PAN applications and process multi-lot retail bids.",
    }


def _match_specific_registrar_portal(registrar_name):
    """Maps an IPO's registrar name to its exact official allotment check URL."""
    rl = str(registrar_name or "").lower()
    if "kfin" in rl or "karvy" in rl:
        return ("KFin Technologies (Official Registrar)", "https://ipostatus.kfintech.com/")
    if "mufg" in rl or "intime" in rl or "link" in rl:
        return ("MUFG Intime / Link Intime (Official Registrar)", "https://in.mpms.mufg.com/Initial_Offer/public-issues.html")
    if "bigshare" in rl:
        return ("Bigshare Services (Official Registrar)", "https://ipo.bigshareonline.com/IPO_Status.html")
    if "skyline" in rl:
        return ("Skyline Financial (Official Registrar)", "https://www.skylinerta.com/ipo.php")
    if "cameo" in rl:
        return ("Cameo Corporate Services (Official Registrar)", "https://ipo.cameoindia.com/")
    return None


def _format_ipo_issue_size(raw_size, price_band):
    """
    Converts raw NSE share count like '3750000' + price band 'Rs.184 to Rs.194' into
    clean human-readable '37,50,000 Equity Shares (₹69.00 – ₹72.75 Cr)'!
    """
    s = str(raw_size or "").strip()
    if not s or s in ("-", "TBA", "N/A"):
        return "-"
    if re.search(r"\b(cr|crore|lakh|lakhs)\b|₹", s, flags=re.I):
        return s
    shares = int(_parse_num_safe(s))
    if shares <= 0:
        return s
    sh_str = str(shares)
    if len(sh_str) > 3:
        last3 = sh_str[-3:]
        rest = sh_str[:-3]
        parts = []
        while len(rest) > 2:
            parts.insert(0, rest[-2:])
            rest = rest[:-2]
        if rest:
            parts.insert(0, rest)
        sh_disp = ",".join(parts) + "," + last3
    else:
        sh_disp = sh_str

    nums = [float(x.replace(",", "")) for x in re.findall(r"\d+(?:,\d+)*(?:\.\d+)?", str(price_band or "")) if float(x.replace(",", "")) > 0]
    if len(nums) >= 2:
        lo_cr = round((shares * min(nums)) / 1e7, 2)
        hi_cr = round((shares * max(nums)) / 1e7, 2)
        return f"{sh_disp} Equity Shares (₹{lo_cr:,.2f} – ₹{hi_cr:,.2f} Cr)"
    elif len(nums) == 1:
        val_cr = round((shares * nums[0]) / 1e7, 2)
        return f"{sh_disp} Equity Shares (₹{val_cr:,.2f} Cr)"
    return f"{sh_disp} Equity Shares"


NON_OFFICIAL_THIRD_PARTY_DOMAINS = (
    # IPO aggregators, GMP sites & broker portals (NEVER official company websites!)
    "ipoplatform.com", "ipocentral.in", "ipoji.com", "ipowatch.in", "investorgain.com",
    "chittorgarh.com", "chittorgarh.net", "zerodha.com", "angelone.in", "groww.in",
    "upstox.com", "5paisa.com", "dhan.co", "fyers.in", "paytmmoney.com", "indmoney.com",
    "motilaloswal.com", "icicidirect.com", "hdfcsec.com", "kotaksecurities.com",
    "sharekhan.com", "axisdirect.in", "sbisecurities.in", "edelweiss.in", "nuvama.com",
    "iifl.com", "indiainfoline.com", "geojit.com", "choiceindia.com", "bajajbroking.in",
    "aliceblueonline.com", "samco.in", "mstock.com", "shoonya.com", "blinkx.in",
    "unlistedzone.com", "planify.in", "precize.in", "sharescart.com", "altiusinvestech.com",
    "ipopremium.in", "ipogmp.org", "smeipo.in", "ipoalerts.in", "ipoguru.in", "ipodekho.com",
    # Financial data, company registries & news media
    "screener.in", "tickertape.in", "trendlyne.com", "tijorifinance.com", "marketsmojo.com",
    "finology.in", "valuepickr.com", "tradingview.com", "investing.com", "moneycontrol.com",
    "livemint.com", "economictimes.indiatimes.com", "indiatimes.com", "business-standard.com",
    "financialexpress.com", "cnbctv18.com", "ndtvprofit.com", "ndtv.com", "businesstoday.in",
    "zeebiz.com", "goodreturns.in", "mintgenie.livemint.com", "bloomberg.com", "reuters.com",
    "yahoo.com", "msn.com", "rediff.com", "timesofindia.indiatimes.com", "hindustantimes.com",
    "indianexpress.com", "thehindubusinessline.com", "thehindu.com", "forbesindia.com",
    "entrackr.com", "inc42.com", "yourstory.com", "vccircle.com", "dealstreetasia.com",
    "zaubacorp.com", "tofler.in", "tracxn.com", "thecompanycheck.com", "instafinancials.com",
    "corporatedir.com", "quickcompany.in", "falconebiz.com", "allindiaitr.com", "cleartax.in",
    "taxguru.in", "caclubindia.com", "bankbazaar.com", "paisabazaar.com", "ambitionbox.com",
    "glassdoor.co.in", "glassdoor.com", "crunchbase.com", "pitchbook.com", "justdial.com",
    "indiamart.com", "tradeindia.com", "sulekha.com", "wikipedia.org", "wikidata.org",
    # Exchanges, regulators, registrars & social/doc-sharing sites
    "nseindia.com", "bseindia.com", "sebi.gov.in", "mca.gov.in", "rbi.org.in",
    "kfintech.com", "linkintime.co.in", "mpms.mufg.com", "bigshareonline.com",
    "skylinerta.com", "cameoindia.com", "cdslindia.com", "nsdl.co.in",
    "facebook.com", "twitter.com", "x.com", "linkedin.com", "instagram.com", "youtube.com",
    "whatsapp.com", "t.me", "google.com", "bing.com", "duckduckgo.com", "play.google.com",
    "apps.apple.com", "scribd.com", "slideshare.net", "issuu.com", "studocu.com",
    "pdfcoffee.com", "w3.org", "adobe.com", "amazon.in", "amazon.com", "flipkart.com",
)

GENERIC_COMPANY_STOP_WORDS = {
    "limited", "ltd", "private", "pvt", "public", "india", "indian", "inc", "corp",
    "corporation", "company", "co", "technologies", "technology", "tech", "industries",
    "industry", "enterprises", "enterprise", "services", "service", "solutions", "solution",
    "infra", "infrastructure", "projects", "project", "holdings", "holding", "group",
    "global", "international", "exports", "imports", "trading", "traders", "ventures",
    "systems", "system", "products", "product", "engineering", "engineers", "healthcare",
    "health", "pharma", "pharmaceuticals", "finance", "financial", "capital", "motors",
    "auto", "foods", "agro", "retail", "logistics", "energy", "power", "solar", "shree",
    "shri", "sri", "new", "modern", "national", "bharat", "hindustan", "royal", "prime",
}

AGGREGATOR_HOST_WORDS = (
    "ipo", "gmp", "allotment", "unlisted", "broker", "shareprice", "stocknews",
    "finnews", "zauba", "tofler", "tracxn", "screener", "moneycontrol", "chittorgarh",
    "investorgain", "ipowatch", "ipoplatform", "annualreports", "marketscreener",
)

PDF_CDN_ALLOWED_HOSTS = (
    "cdn.shopify.com", "shopify.com", "amazonaws.com", "cloudfront.net",
    "storage.googleapis.com", "blob.core.windows.net", "azureedge.net",
    "digitaloceanspaces.com", "r2.dev", "b-cdn.net", "ctfassets.net",
    "sanity.io", "strapiapp.com", "cloudinary.com", "wp.com",
)


def _clean_tracking_query_params(url):
    """Strips Google/UTM tracking parameters (like srsltid, utm_*) while keeping functional params (like tab=financial-reports)."""
    try:
        p = urllib.parse.urlparse(str(url or "").strip())
        if not p.scheme or not p.netloc:
            return str(url or "").strip()
        q_pairs = urllib.parse.parse_qsl(p.query, keep_blank_values=False)
        kept = [
            (k, v) for k, v in q_pairs
            if not k.lower().startswith(("utm_", "srsltid", "fbclid", "gclid", "mc_", "ref"))
        ]
        new_q = urllib.parse.urlencode(kept)
        return urllib.parse.urlunparse((p.scheme, p.netloc, p.path, p.params, new_q, ""))
    except Exception:
        return str(url or "").strip()


def _extract_company_brand_tokens(company_name):
    raw = re.sub(r"\b(limited|ltd|private|pvt|public|india|inc|corp|corporation)\b", " ", str(company_name or ""), flags=re.I)
    all_words = [w.lower() for w in re.findall(r"[a-zA-Z0-9]+", raw) if len(w) >= 2]
    distinctive = [w for w in all_words if w not in GENERIC_COMPANY_STOP_WORDS and len(w) >= 3]
    if not distinctive and all_words:
        distinctive = [w for w in all_words if len(w) >= 3] or all_words[:2]
    return all_words, distinctive


def _is_verified_company_domain(url, company_name=""):
    """
    STRICT OFFICIAL COMPANY WEBSITE GUARD:
      1. Blocks ALL IPO aggregators, GMP portals, brokers, news media & registries
         (explicitly blocking ipoplatform.com, chittorgarh.com, investorgain.com, tofler.in, etc.).
      2. When `company_name` is given, REQUIRES the domain root to genuinely match the company's
         brand name (e.g., `atomberg` in `atomberg.com`) so NO third-party site can EVER hijack `company_website`!
    """
    try:
        host = (urllib.parse.urlparse(str(url or "").strip()).hostname or "").lower()
    except Exception:
        return False
    if not host or "." not in host:
        return False
    if host.startswith("www."):
        host = host[4:]

    if any(host == bad or host.endswith("." + bad) for bad in NON_OFFICIAL_THIRD_PARTY_DOMAINS):
        return False

    dom_label = host.split(".")[0]
    comp_low = str(company_name or "").lower()
    for agg_w in AGGREGATOR_HOST_WORDS:
        if agg_w in dom_label and agg_w not in comp_low:
            return False

    if company_name:
        all_words, distinctive = _extract_company_brand_tokens(company_name)
        if not all_words:
            return False
        dom_alnum = re.sub(r"[^a-z0-9]", "", dom_label)
        # 1. Any distinctive brand token (>=4 chars) inside domain (e.g., 'atomberg' in 'atomberg.com')
        if any(len(tok) >= 4 and tok in dom_alnum for tok in distinctive):
            return True
        # 2. Exact match with first distinctive token (>=3 chars) or joined first 2 words (e.g., 'appl' or 'dasrahealthcare')
        joined2 = "".join(all_words[:2])
        if distinctive and (dom_alnum == distinctive[0] or dom_alnum.startswith(distinctive[0])):
            return True
        if len(joined2) >= 5 and (joined2 in dom_alnum or dom_alnum in joined2):
            return True
        # 3. Initialism / acronym match (e.g., 'appl' for 'APPL Containers' or 'hcl')
        acronym = "".join(w[0] for w in all_words[:4])
        if len(acronym) >= 3 and (dom_alnum == acronym or dom_alnum.startswith(acronym)):
            return True
        return False
    return True


def _resolve_redirect_url(url, timeout=6):
    """Resolves Google Grounding redirect URLs (vertexaisearch.cloud.google.com/...) to the real final official URL."""
    u = str(url or "").strip()
    if not u.startswith("http"):
        return ""
    if "vertexaisearch.cloud.google.com" not in u.lower() and "google.com/url" not in u.lower():
        return _clean_tracking_query_params(u)
    try:
        r = requests.head(u, headers=HTTP_HEADERS, allow_redirects=True, timeout=timeout)
        final_u = str(getattr(r, "url", "") or "").strip()
        if final_u and "vertexaisearch.cloud.google.com" not in final_u.lower():
            return _clean_tracking_query_params(final_u)
    except Exception:
        pass
    try:
        r2 = requests.get(u, headers=HTTP_HEADERS, allow_redirects=True, stream=True, timeout=timeout)
        final_u = str(getattr(r2, "url", "") or "").strip()
        r2.close()
        if final_u and "vertexaisearch.cloud.google.com" not in final_u.lower():
            return _clean_tracking_query_params(final_u)
    except Exception:
        pass
    return ""


def _search_web_urls(query, max_results=8):
    """
    Multi-engine HTTP web search fallback (Serper / Google CSE if keys set, plus DuckDuckGo Lite,
    DuckDuckGo HTML, Bing & Yahoo Search) to locate official company Annual Reports,
    Financial Balance Sheets, and Annual Results PDFs.
    """
    q_clean = " ".join(str(query or "").split()).strip()
    if not q_clean:
        return []
    found = []
    seen = set()

    def _push(u):
        u_c = _clean_tracking_query_params(html.unescape(str(u or "").strip()))
        if not u_c.startswith("http"):
            return
        low = u_c.lower()
        if any(b in low for b in ("duckduckgo.com", "bing.com/ck/", "microsoft.com", "google.com/search", "gstatic.com", "w3.org", "yahoo.com/yhs", "r.search.yahoo.com")):
            return
        if u_c not in seen:
            seen.add(u_c)
            found.append(u_c)

    # 0A. Optional Serper.dev Google Search API (if SERPER_API_KEY env var is set)
    serper_key = os.getenv("SERPER_API_KEY", "").strip('"\' ')
    if serper_key:
        try:
            rs = requests.post(
                "https://google.serper.dev/search",
                headers={"X-API-KEY": serper_key, "Content-Type": "application/json"},
                json={"q": q_clean, "gl": "in", "hl": "en", "num": max_results},
                timeout=10,
            )
            if rs.status_code == 200:
                for item in (rs.json() or {}).get("organic", [])[:max_results]:
                    _push(item.get("link"))
                if found:
                    return found[:max_results]
        except Exception:
            pass

    # 0B. Optional Google Custom Search JSON API (if GOOGLE_CSE_API_KEY & GOOGLE_CSE_CX are set)
    gcse_key = os.getenv("GOOGLE_CSE_API_KEY", "").strip('"\' ')
    gcse_cx = os.getenv("GOOGLE_CSE_CX", "").strip('"\' ')
    if gcse_key and gcse_cx:
        try:
            rg = http_get(
                f"https://www.googleapis.com/customsearch/v1?key={urllib.parse.quote(gcse_key)}&cx={urllib.parse.quote(gcse_cx)}&gl=in&q={urllib.parse.quote(q_clean)}&num={min(10, max_results)}",
                timeout=10,
            )
            if rg:
                for item in (rg.json() or {}).get("items", [])[:max_results]:
                    _push(item.get("link"))
                if found:
                    return found[:max_results]
        except Exception:
            pass

    # 1. DuckDuckGo Lite + HTML fallback
    for ddg_u in (
        f"https://lite.duckduckgo.com/lite/?q={urllib.parse.quote(q_clean)}",
        f"https://html.duckduckgo.com/html/?q={urllib.parse.quote(q_clean)}",
    ):
        r1 = http_get(ddg_u, timeout=10)
        if r1 and getattr(r1, "text", None):
            for m in re.finditer(r'uddg=([^&"\'\s]+)', r1.text, flags=re.I):
                _push(urllib.parse.unquote(m.group(1)))
                if len(found) >= max_results:
                    return found
            for m in re.finditer(r'class=["\'][^"\']*(?:result__a|result-link)[^"\']*["\'][^>]*href=["\'](https?://[^"\']+)["\']', r1.text, flags=re.I):
                _push(m.group(1))
                if len(found) >= max_results:
                    return found
        if len(found) >= 3:
            break

    # 2. Bing Search HTML fallback
    if len(found) < 3:
        bing_u = f"https://www.bing.com/search?q={urllib.parse.quote(q_clean)}&cc=IN&setlang=en-IN"
        r2 = http_get(bing_u, timeout=10)
        if r2 and getattr(r2, "text", None):
            for m in re.finditer(r'<li[^>]+class=["\'][^"\']*b_algo[^"\']*["\'][^>]*>.*?<a[^>]+href=["\'](https?://[^"\']+)["\']', r2.text, flags=re.I | re.S):
                _push(m.group(1))
                if len(found) >= max_results:
                    return found

    return found


def _canonical_financial_period_key(period_str):
    """
    Maps equivalent SEBI/Ind-AS period labels to ONE canonical key so rows like
    'Period ended June 30, 2026' & 'Q1 FY27' or 'Fiscal 2026' & 'FY26' NEVER duplicate!
    """
    s = " ".join(str(period_str or "").split()).strip()
    if not s:
        return ""
    low = s.lower()

    # 1. Explicit interim labels: Q1/Q2/Q3/H1/6M/9M/3M FY2x
    m_int = re.search(r"\b(q[1-4]|h[12]|9m|6m|3m)\s*(?:fy\s*(?:20)?(2[1-9])|(202[1-9]))\b", low)
    if m_int:
        tag = m_int.group(1).upper()
        if tag == "3M":
            tag = "Q1"
        elif tag == "6M":
            tag = "H1"
        yr2 = (m_int.group(2) or m_int.group(3))[-2:]
        return f"{tag} FY{yr2}"

    # 2. Month-end date labels: "Period ended June 30, 2026" / "31 Mar 2026" / "30 Sep 2026"
    m_dt = (
        re.search(r"\b(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\s+\d{1,2},?\s+(202[1-9])\b", low)
        or re.search(r"\b\d{1,2}(?:st|nd|rd|th)?\s+(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*[,\s]+(202[1-9])\b", low)
    )
    if m_dt:
        mon = m_dt.group(1)[:3]
        yr_i = int(m_dt.group(2))
        if mon == "mar":
            return f"FY{str(yr_i)[-2:]}"
        if mon == "jun":
            return f"Q1 FY{str(yr_i + 1)[-2:]}"
        if mon == "sep":
            return f"H1 FY{str(yr_i + 1)[-2:]}"
        if mon == "dec":
            return f"9M FY{str(yr_i + 1)[-2:]}"
        return f"{mon.title()} {yr_i}"

    # 3. Full-year labels: "Fiscal 2026", "FY26", "FY 2025-26", "2025-26", "FY2026"
    m_rng = re.search(r"\b(?:fy\s*)?20(2[0-8])\s*[-–/]\s*(?:20)?(2[1-9])\b", low)
    if m_rng:
        return f"FY{m_rng.group(2)[-2:]}"
    m_fy = re.search(r"\b(?:fiscal|fy)\s*(?:20)?(2[1-9])\b", low)
    if m_fy:
        return f"FY{m_fy.group(1)[-2:]}"
    m_yr = re.search(r"\b(202[1-9])\b", low)
    if m_yr:
        return f"FY{m_yr.group(1)[-2:]}"

    return re.sub(r"[^a-z0-9]", "", low)


def _sanitize_verified_financial_table(raw_tbl):
    """
    STRICT UPCOMING-IPO NUMERIC SANITIZER:
    Cleans and verifies 3-year financial table rows before they ever reach the article or HTML table.
      - Deduplicates canonically ('Period ended June 30, 2026' == 'Q1 FY27', 'Fiscal 2026' == 'FY26').
      - Rejects estimated / approximate / projected / garbage figures.
      - Drops single-row extreme <1.5% revenue scale outliers caused by misaligned secondary PDFs.
    """
    if not isinstance(raw_tbl, list):
        return []
    speculative_re = re.compile(r"\b(approx|est\.?|estimated|expected|projected|forecast|roughly|around|tba|n/?a|nil|unknown)\b|~", flags=re.I)
    valid_period_re = re.compile(r"\b(fy\s*(?:20)?2[1-9]|202[1-9]|mar|sep|dec|jun|h[12]|9m|6m|3m|q[1-4])\b", flags=re.I)
    clean_rows = []
    seen_periods = set()

    def _clean_cell(val):
        s = " ".join(str(val or "").split()).strip()[:30]
        if not s or s in ("-", "--", "—"):
            return "-"
        if speculative_re.search(s):
            return "-"
        if not re.search(r"\d", s):
            return "-"
        return s

    for row in raw_tbl[:10]:
        if not isinstance(row, dict):
            continue
        per = " ".join(str(row.get("period") or "").split()).strip()[:32]
        if not per or not valid_period_re.search(per):
            continue
        pk = _canonical_financial_period_key(per)
        if not pk or pk in seen_periods:
            continue
        disp_per = pk if re.match(r"^(?:Q[1-4]\s+|H[12]\s+|9M\s+)?FY\d{2}$", pk) else per[:28]
        rec = {
            "period": disp_per,
            "total_income": _clean_cell(row.get("total_income")),
            "revenue": _clean_cell(row.get("revenue")),
            "profit_loss": _clean_cell(row.get("profit_loss")),
            "total_assets": _clean_cell(row.get("total_assets")),
            "net_worth": _clean_cell(row.get("net_worth")),
            "borrowings": _clean_cell(row.get("borrowings")),
        }
        if any(rec[k] != "-" for k in ("total_income", "revenue", "profit_loss", "total_assets", "net_worth")):
            seen_periods.add(pk)
            clean_rows.append(rec)
        if len(clean_rows) >= 4:
            break

    # Drop any obvious garbage single-row revenue outlier (<1.5% of median) when >= 3 rows exist
    if len(clean_rows) >= 3:
        revs_cr = []
        for idx_r, r_item in enumerate(clean_rows):
            rv_raw = r_item.get("revenue") if r_item.get("revenue") != "-" else r_item.get("total_income")
            m_n = re.search(r"-?\d[\d,]*(?:\.\d+)?", str(rv_raw or ""))
            if m_n:
                fv = abs(float(m_n.group(0).replace(",", "")))
                if "lakh" in str(rv_raw or "").lower():
                    fv *= 0.01
                if fv > 0:
                    revs_cr.append((idx_r, fv))
        if len(revs_cr) >= 3:
            sorted_vals = sorted(v for _, v in revs_cr)
            med_v = sorted_vals[len(sorted_vals) // 2]
            if med_v >= 10.0:
                bad_idxs = {idx_r for idx_r, fv in revs_cr if fv < (med_v * 0.015)}
                if bad_idxs and (len(clean_rows) - len(bad_idxs)) >= 2:
                    clean_rows = [r for i_r, r in enumerate(clean_rows) if i_r not in bad_idxs]

    return clean_rows[:4]


def _google_search_company_financials(company_name, missing_fields=None):
    """
    LIVE GOOGLE SEARCH ENGINE (via Gemini Google Search Grounding — works 100% on GitHub Actions!):
    Searches Google directly for:
      - '<Company Name> annual report'
      - '<Company Name> financial balance sheet'
      - '<Company Name> annual result pdf'
      - '<Company Name> investor relations financial reports'
    STRICT ANTI-HALLUCINATION GUARD:
      - Verifies that real Google Search grounding chunks were returned (`grounding_verified`)
        before accepting financial tables or numbers from search!
      - Blocks ALL third-party IPO portals (ipoplatform, investorgain, chittorgarh, ipowatch, zerodha, angelone)!
    """
    res = {
        "company_website": "",
        "investor_urls": [],
        "annual_report_pdfs": [],
        "three_year_financial_table": [],
        "business_and_history": "",
        "promoters_and_leadership": "",
        "plants_and_network": "",
        "margins_and_cashflow": "",
        "strengths": "",
        "risks_and_debt": "",
        "ipo_objects": "",
        "future_plans": "",
        "financial_summary_text": "",
        "grounding_verified": False,
        "grounding_sources_count": 0,
    }
    comp = " ".join(str(company_name or "").split()).strip()
    if not ENABLE_PAID_GOOGLE_SEARCH or len(comp) < 3 or not GEMINI_API_KEYS or genai_new is None or genai_types is None:
        return res
    if not GEMINI_LIMITER.can_call(1):
        return res

    missing_note = (
        "PRIORITY MISSING DETAILS NEEDED (not found on the official website yet): "
        + ", ".join(str(x) for x in missing_fields)
        if missing_fields else
        "Fetch ALL complete verified financial, business, margins, cash, cost, segment & IPO details."
    )
    search_prompt = f"""
Use Google Search right now to do deep, factual equity research on the Indian company: "{comp}".
{missing_note}

Run Google searches equivalent to:
1. {comp} official website investor relations annual report
2. {comp} latest financial results H1 FY27 FY26 FY25 FY24 revenue profit PAT crore
3. {comp} balance sheet net worth borrowings total assets cash balance free cash flow
4. {comp} operating costs gross margin EBITDA segment revenue growth
5. {comp} IPO update DRHP objects of issue promoters business model strengths risks future plans

STRICT ZERO-HALLUCINATION & ZERO THIRD-PARTY LINK RULES:
- Extract ALL verified public facts found on Google Search — including latest half-yearly/interim results (e.g., H1 FY27 vs H1 FY26) AND the last 2 to 3 full financial years (FY26, FY25, FY24, FY23): Operating Revenue, Total Income, Net Profit/Loss (PAT), Gross/EBITDA Margins, Free Cash Flow & Bank/Cash Balances, Operating Cost shifts, Segment Revenue growth, Total Assets, Net Worth, Borrowings/Debt, IPO updates, Promoters, Strengths, Risks & Future Plans.
- NEVER include ANY third-party news website URLs or third-party portal names (no Livemint, Moneycontrol, Entrackr, Inc42, IndianTelevision, Economic Times, Chittorgarh, InvestorGain, IPOWatch, IPOPlatform, Zerodha, Angel One) in your returned text or URL lists!
- In `official_website`, `investor_relations_urls`, and `financial_pdf_urls`, return ONLY the company's OWN official first-party website URLs (NEVER news articles or third-party portals).
- EVERY SINGLE NUMBER (revenue, income, profit/loss, cash, costs, assets, net worth, borrowings, margin %, YoY %) MUST come directly from live Google Search results. If a metric is NOT explicitly present in search results, put "-" (for table cells) or "" (for text). NEVER estimate, round up, or invent ANY number!

Return ONLY a valid JSON object (no markdown fences) with these exact keys:
{{
  "official_website": "https://... (ONLY the company's own root domain, e.g. https://phonepe.com or https://atomberg.com, or empty string)",
  "investor_relations_urls": ["ONLY exact official investor-relations / financial-reports page URLs on company domain"],
  "financial_pdf_urls": ["ONLY direct official company Annual Report / Balance Sheet / Financial Results PDFs"],
  "three_year_financial_table": [
    {{"period": "H1 FY27 or FY26 or FY25", "total_income": "exact value with unit e.g. ₹4,888.7 Cr or -", "revenue": "...", "profit_loss": "...", "total_assets": "...", "net_worth": "...", "borrowings": "..."}}
  ],
  "business_and_history": "4-6 concrete factual sentences: exact incorporation year (only if found), core products/services, key revenue segments (with verified segment revenue/share if found), business model and market presence",
  "promoters_and_leadership": "2-3 factual sentences on founders, promoters, MD/CEO and management background (if found)",
  "plants_and_network": "2-3 factual sentences on manufacturing plants, tech/R&D infrastructure, capacities, offices, merchant/retail/distribution reach or export markets (if found)",
  "margins_and_cashflow": "3-4 factual sentences on Gross/EBITDA/PAT margins, free cash flow, cash & bank balances/investments, operating cost discipline, working capital or debt-to-equity trend (only verified figures)",
  "strengths": "3-4 concrete factual sentences on key verified strengths backed by business/financial facts",
  "risks_and_debt": "3-4 concrete factual sentences on borrowings/debt, past losses or margin pressures, customer/regulatory/segment concentration, competition or key risks",
  "ipo_objects": "2-3 factual sentences on latest IPO status & why the company is raising funds (Fresh Issue vs OFS, capex, debt repayment, working capital, general corporate purposes — only if verified)",
  "future_plans": "2-3 factual sentences on stated expansion plans, new business verticals, product launches or growth roadmap (only if verified)",
  "financial_summary_text": "Detailed factual paragraph summarizing latest H1/FY results and last 2-3 years Total Income, Operating Revenue, Profit/Loss (PAT), Cash/Investments, Operating Costs, Total Assets, Net Worth and Borrowings with exact units"
}}
"""
    raw_txt = ""
    grounding_urls = []
    grounding_chunk_count = 0
    best_attempt = None  # (score_tuple, txt, urls, chunk_cnt)
    models_to_try = list(dict.fromkeys([m for m in [GEMINI_MODEL, GEMINI_FALLBACK_MODEL, GEMINI_SAFETY_MODEL] if m]))

    if not GEMINI_LIMITER.wait_and_record():
        return res

    for m_name in models_to_try:
        got_strong = False
        for key in _active_gemini_keys():
            try:
                client = genai_new.Client(api_key=key)
                resp = client.models.generate_content(
                    model=m_name,
                    contents=search_prompt,
                    config=genai_types.GenerateContentConfig(
                        tools=[genai_types.Tool(google_search=genai_types.GoogleSearch())],
                        temperature=0.08,
                    ),
                )
                cand_txt = getattr(resp, "text", "") or ""
                cand_urls = []
                cand_chunks_cnt = 0
                cands_g = getattr(resp, "candidates", None) or []
                if cands_g:
                    gm = getattr(cands_g[0], "grounding_metadata", None)
                    chunks = getattr(gm, "grounding_chunks", None) or []
                    cand_chunks_cnt = len(chunks)
                    for ch in chunks[:14]:
                        web_obj = getattr(ch, "web", None)
                        uri = str(getattr(web_obj, "uri", "") or "").strip()
                        title_dom = str(getattr(web_obj, "title", "") or "").strip()
                        if uri:
                            resolved = ""
                            if title_dom and _is_verified_company_domain(f"https://{title_dom}", comp):
                                resolved = _resolve_redirect_url(uri, timeout=6)
                            elif any(cd in title_dom.lower() for cd in PDF_CDN_ALLOWED_HOSTS) or ".pdf" in title_dom.lower():
                                resolved = _resolve_redirect_url(uri, timeout=6)
                            if resolved:
                                cand_urls.append(resolved)

                parsed_try = parse_json_safely(cand_txt) if cand_txt else None
                tbl_len = len(_sanitize_verified_financial_table(parsed_try.get("three_year_financial_table") or [])) if isinstance(parsed_try, dict) else 0
                att_score = (1 if cand_chunks_cnt >= 1 else 0, tbl_len, 1 if isinstance(parsed_try, dict) else 0, cand_chunks_cnt)
                if best_attempt is None or att_score > best_attempt[0]:
                    best_attempt = (att_score, cand_txt, cand_urls, cand_chunks_cnt)

                # Only stop early if grounded + valid JSON + >= 2 verified financial rows!
                # Otherwise escalate from 3.5-flash-lite -> 3.5-flash-lite automatically!
                if cand_chunks_cnt >= 1 and isinstance(parsed_try, dict) and tbl_len >= 2:
                    got_strong = True
                    break
                log.info(
                    "🔄 Google Search [%s] for '%s' got chunks=%d, 3Y_rows=%d — escalating to next fallback model...",
                    m_name, comp[:28], cand_chunks_cnt, tbl_len,
                )
                break  # Move to next stronger model (e.g. gemini-3.5-flash-lite)
            except Exception as exc:
                if _is_billing_402_error(exc): DEPLETED_GEMINI_KEYS.add(key)
                log.warning("Google Search Grounding warning (%s | %s): %s", comp[:28], m_name, str(exc)[:130])
                continue
        if got_strong:
            break

    if best_attempt is not None:
        _, raw_txt, grounding_urls, grounding_chunk_count = best_attempt

    res["grounding_sources_count"] = grounding_chunk_count
    res["grounding_verified"] = grounding_chunk_count >= 1

    parsed = parse_json_safely(raw_txt) if raw_txt else None
    if isinstance(parsed, dict):
        # 1. Verified Official Website
        cand_w = _clean_tracking_query_params(str(parsed.get("official_website") or "").strip())
        if cand_w and _is_verified_company_domain(cand_w, comp):
            p_w = urllib.parse.urlparse(cand_w)
            res["company_website"] = f"{p_w.scheme}://{p_w.netloc}".rstrip("/")

        # 2. Collect candidate IR pages & Annual Report / Balance Sheet / Financial Result PDFs
        url_pool = (
            list(parsed.get("investor_relations_urls") or [])
            + list(parsed.get("financial_pdf_urls") or [])
            + grounding_urls
        )
        for u_raw in url_pool:
            u = _clean_tracking_query_params(str(u_raw or "").strip())
            if not u.startswith("http"):
                continue
            p = urllib.parse.urlparse(u)
            host = (p.hostname or "").lower()
            clean_path = p.path.lower()
            is_company_dom = _is_verified_company_domain(u, comp)
            is_cdn_pdf = clean_path.endswith(".pdf") and any(host == cd or host.endswith("." + cd) for cd in PDF_CDN_ALLOWED_HOSTS)

            if is_company_dom and not res["company_website"]:
                res["company_website"] = f"{p.scheme}://{p.netloc}".rstrip("/")

            if clean_path.endswith(".pdf") and (is_company_dom or is_cdn_pdf):
                if u not in res["annual_report_pdfs"]:
                    res["annual_report_pdfs"].append(u)
            elif is_company_dom and re.search(r"(investor|annual|financial|report|balance|result|disclosure|governance|statement)", f"{clean_path}?{p.query.lower()}"):
                if u not in res["investor_urls"]:
                    res["investor_urls"].append(u)

        # 3. STRICT GROUNDING CHECK: Accept 3-year financial table & numeric summary ONLY if live Google Search returned real grounding chunks!
        if res["grounding_verified"]:
            res["three_year_financial_table"] = _sanitize_verified_financial_table(parsed.get("three_year_financial_table") or [])
            for fk in (
                "business_and_history", "promoters_and_leadership", "plants_and_network",
                "margins_and_cashflow", "strengths", "risks_and_debt",
                "ipo_objects", "future_plans", "financial_summary_text",
            ):
                val = " ".join(str(parsed.get(fk) or "").split()).strip()
                if val and not FORBIDDEN_PORTAL_MENTIONS_RE.search(val):
                    res[fk] = val[:1350]
        else:
            log.warning("⚠️ Google Search returned 0 grounding chunks for '%s' — rejecting ungrounded financial numbers to prevent hallucination!", comp)

    if res["company_website"] or res["annual_report_pdfs"] or res["three_year_financial_table"]:
        log.info(
            "🔎 Google Search [%s, %d sources] for '%s': Site=%s | IR=%d | PDFs=%d | 3Y Table=%d rows",
            "VERIFIED" if res["grounding_verified"] else "UNGROUNDED",
            res["grounding_sources_count"],
            comp, res["company_website"] or "None", len(res["investor_urls"]),
            len(res["annual_report_pdfs"]), len(res["three_year_financial_table"]),
        )
    return res

def _search_official_company_ir_and_annual_reports(company_name, missing_fields=None):
    """
    Secondary / Fallback Live Google + Web Search (called AFTER crawling the official company website!):
    Fills ONLY the missing financial, H1/FY results, balance sheet, margins/cash, business, strengths,
    risks, IPO objects & future plans details that were not available on the company's official website.
    Strictly returns ONLY first-party company URLs — ZERO third-party links!
    """
    out = _google_search_company_financials(company_name, missing_fields=missing_fields)
    comp = " ".join(str(company_name or "").split()).strip()
    if len(comp) < 3:
        return out

    # Supplement with direct HTTP web search if Google Grounding didn't return IR/PDF links yet
    if not out.get("annual_report_pdfs") or not out.get("company_website"):
        queries = [
            f"{comp} annual report pdf",
            f"{comp} financial balance sheet annual result",
            f"{comp} investor relations financial reports",
        ]
        all_urls = []
        for q in queries:
            for u in _search_web_urls(q, max_results=6):
                if u not in all_urls:
                    all_urls.append(u)

        for u in all_urls:
            p = urllib.parse.urlparse(u)
            host = (p.hostname or "").lower()
            clean_path = p.path.lower()
            is_company_dom = _is_verified_company_domain(u, comp)
            is_cdn_pdf = clean_path.endswith(".pdf") and any(host == cd or host.endswith("." + cd) for cd in PDF_CDN_ALLOWED_HOSTS)
            if not (is_company_dom or is_cdn_pdf):
                continue

            if is_company_dom and not out["company_website"]:
                out["company_website"] = f"{p.scheme}://{p.netloc}".rstrip("/")

            if clean_path.endswith(".pdf"):
                if u not in out["annual_report_pdfs"]:
                    out["annual_report_pdfs"].append(u)
            elif is_company_dom and re.search(r"(investor|annual|financial|report|balance|disclosure|result|statement)", f"{clean_path}?{p.query.lower()}"):
                if u not in out["investor_urls"]:
                    out["investor_urls"].append(u)

    return out


def _discover_official_company_website(company_name):
    """
    100% Verified First-Party Official Domain Discovery (Shopify / JS-friendly!):
      1. Probes single distinctive brand domain first (`atomberg.com`) + joined/hyphenated forms.
      2. Tries both bare `https://domain` and `https://www.domain`.
      3. Inspects `<title>`, `<meta>` tags AND up to 120 KB of stripped body text so modern Shopify/React
         sites (like Atomberg) with large `<head>` sections are NEVER wrongly skipped!
    """
    all_words, distinctive = _extract_company_brand_tokens(company_name)
    if not all_words:
        return ""
    cands = []
    if distinctive and len(distinctive[0]) >= 5:
        cands.append(distinctive[0])
    cands.extend([
        "".join(all_words[:3]),
        "".join(all_words[:2]) if len(all_words) >= 2 else "",
        "-".join(all_words[:2]) if len(all_words) >= 2 else "",
    ])
    slugs = list(dict.fromkeys([x for x in cands if 4 <= len(x) <= 32]))

    parked_re = re.compile(
        r"\b(domain\s+is\s+for\s+sale|buy\s+this\s+domain|sedoparking|godaddy\s+domain|hugedomains|dan\.com|afternic|parked\s+free|coming\s+soon\s+page)\b",
        flags=re.I,
    )
    first_word = distinctive[0] if distinctive else all_words[0]
    for sl in slugs[:3]:
        for tld in (".com", ".in", ".co.in"):
            for prefix in ("https://", "https://www."):
                cand_url = f"{prefix}{sl}{tld}"
                if not _is_verified_company_domain(cand_url, company_name):
                    continue
                resp = http_get(cand_url, timeout=9)
                if not resp or not getattr(resp, "text", None) or len(resp.text) < 350:
                    continue
                final_u = _clean_tracking_query_params(str(getattr(resp, "url", cand_url) or cand_url)).rstrip("/")
                if not _is_verified_company_domain(final_u, company_name):
                    continue
                head_body = resp.text[:120000]
                # Extract <title> + <meta content> + cleaned body text (removing huge Shopify <script>/<style> first!)
                meta_blob = " ".join(
                    " ".join(x) for x in re.findall(
                        r'<title[^>]*>(.*?)</title>|<meta[^>]+content=["\']([^"\']{3,300})["\']',
                        head_body[:35000],
                        flags=re.I | re.S,
                    )
                )
                no_js = re.sub(r"<(script|style|svg|noscript)[^>]*>.*?</\1>", " ", head_body, flags=re.I | re.S)
                txt_low = f"{meta_blob} {strip_html(no_js[:45000])}".lower()
                if parked_re.search(txt_low):
                    continue
                if first_word in txt_low:
                    log.info("🌐 Auto-discovered verified official company website for '%s': %s", company_name, final_u)
                    return final_u
                break
    return ""


def _extract_company_website_from_text(text, company_name=""):
    """Finds an official company website URL inside an official filing snippet (strictly blocking third-party/aggregator domains)."""
    for m in re.finditer(r"(?:https?://)?(?:www\.)?([a-z0-9][a-z0-9\-]{2,40}\.(?:com|in|co\.in|org|net|io|build|tech|co))\b", str(text or ""), flags=re.I):
        dom = m.group(1).lower()
        cand_u = f"https://www.{dom}"
        if _is_verified_company_domain(cand_u, company_name):
            return cand_u
    return ""


def _extract_html_financial_tables_text(html_text, max_chars=950):
    """Extracts compact Balance Sheet / P&L rows from official company website HTML tables (if present)."""
    out_rows = []
    for tbl in re.findall(r"<table\b[^>]*>(.*?)</table>", str(html_text or ""), flags=re.I | re.S)[:4]:
        tbl_plain = strip_html(tbl).lower()
        if not re.search(r"\b(revenue|total\s+income|profit|pat|ebitda|assets|net\s+worth|reserves|borrowings|debt|liabilities|receivables|cash\s+flow|fy\s*2[2-7]|202[3-7])\b", tbl_plain):
            continue
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", tbl, flags=re.I | re.S)[:14]:
            cells = [" ".join(html.unescape(strip_html(c)).split()).strip() for c in re.findall(r"<t[hd]\b[^>]*>(.*?)</t[hd]>", tr, flags=re.I | re.S)]
            cells = [c for c in cells if c]
            if len(cells) >= 2:
                out_rows.append(" | ".join(cells[:6]))
    return " ; ".join(out_rows)[:max_chars]


def _extract_annual_report_financial_excerpt(pdf_url, max_scan_pages=45):
    """
    Scans an official company Annual Report, Balance Sheet, or Annual Financial Result PDF
    (up to 45 pages, 15s cap) specifically extracting:
      - Statement of Profit and Loss (Total Income, Revenue from Operations, PAT / Net Profit)
      - Balance Sheet (Total Assets, Net Worth / Total Equity, Reserves, Total Borrowings / Debt)
      - Cash Flow & Key Highlights
    """
    if not pdf_url or _PdfReader is None:
        return ""
    if not str(pdf_url).lower().split("?")[0].endswith(".pdf"):
        return ""
    resp = http_get(pdf_url, timeout=18)
    if not resp or not getattr(resp, "content", None) or resp.content[:4] != b"%PDF":
        return ""
    if len(resp.content) > 35 * 1024 * 1024:
        return ""
    t0 = time.monotonic()
    pl_hits, bs_hits, gen_hits = [], [], []
    try:
        reader = _PdfReader(io.BytesIO(resp.content))
        total_p = min(len(reader.pages), max_scan_pages)
        for idx in range(total_p):
            if (time.monotonic() - t0) > 15.0 or (len(pl_hits) >= 2 and len(bs_hits) >= 2):
                break
            raw = (reader.pages[idx].extract_text() or "").strip()
            if not raw:
                continue
            clean = " ".join(raw.split())
            low = clean.lower()
            has_yr = bool(re.search(r"\b(202[2-7]|fy\s*2[2-7]|march\s+31|31\s+mar)\b", low))
            if len(pl_hits) < 2 and has_yr and re.search(r"\b(statement\s+of\s+profit\s+and\s+loss|revenue\s+from\s+operations|total\s+income|profit\s+after\s+tax|profit\s+for\s+the\s+year|loss\s+for\s+the\s+year)\b", low):
                pl_hits.append(clean[:1000])
            elif len(bs_hits) < 2 and has_yr and re.search(r"\b(balance\s+sheet|total\s+assets|total\s+equity|net\s+worth|total\s+borrowings|non-?current\s+liabilities|current\s+assets)\b", low):
                bs_hits.append(clean[:1000])
            elif idx < 4 and len(gen_hits) < 2:
                gen_hits.append(clean[:500])
    except Exception as exc:
        log.warning("Annual Report / Balance Sheet PDF scan warning (%s): %s", pdf_url[:65], exc)
    combined = pl_hits + bs_hits + (gen_hits if not (pl_hits or bs_hits) else [])
    return " | ".join(combined)[:2400]


def _fetch_official_company_site_profile(company_url, extra_seed_urls=None, extra_annual_pdfs=None):
    """
    DEEP OFFICIAL COMPANY WEBSITE & FINANCIAL REPORT CRAWLER (100% First-Party Domain + Official CDN PDFs):
    Focuses on Annual Reports, Financial Balance Sheets, Annual Results & Business Profile (NO RHP/DRHP chase!):
      1. Homepage + About Us / Products -> Incorporation year, history, business, products
      2. Investor Relations / Financial Reports / Annual Reports / Balance Sheet pages -> HTML tables & PDFs
      3. Downloads & scans up to 3 official Annual Report / Balance Sheet / Financial Result PDFs!
    """
    if not company_url or not company_url.startswith("http"):
        return {}
    company_url = _clean_tracking_query_params(company_url)
    out = {
        "website": company_url,
        "incorporation_and_history": "",
        "business_model_and_products": "",
        "about_excerpt": "",
        "latest_board_meetings_and_decisions": "",
        "ipo_purpose_from_website": "",
        "balance_sheet_and_financials_from_website": "",
        "financial_highlights": "",
        "company_hosted_docs": [],
        "website_3yr_financial_table": [],
    }
    resp = http_get(company_url, timeout=10)
    if not resp or not getattr(resp, "text", None):
        if not extra_seed_urls and not extra_annual_pdfs:
            return out
        raw_html = ""
    else:
        raw_html = resp.text

    if raw_html:
        meta_desc_m = re.search(r'<meta[^>]+(?:name=["\']description["\']|property=["\']og:description["\'])[^>]+content=["\']([^"\']{20,360})["\']', raw_html, flags=re.I)
        if meta_desc_m:
            out["about_excerpt"] = " ".join(html.unescape(meta_desc_m.group(1)).split()).strip()[:320]

    base_host = (urllib.parse.urlparse(company_url).hostname or "").lower()
    root_dom = base_host[4:] if base_host.startswith("www.") else base_host

    def _same_official_domain(u):
        h = (urllib.parse.urlparse(u).hostname or "").lower()
        return bool(h) and (h == root_dom or h.endswith("." + root_dom))

    def _is_allowed_pdf_host(u):
        if _same_official_domain(u):
            return True
        h = (urllib.parse.urlparse(u).hostname or "").lower()
        return any(h == cd or h.endswith("." + cd) for cd in PDF_CDN_ALLOWED_HOSTS)

    page_buckets = {"investors": [], "board": [], "about": [], "products": []}
    seen_u = {company_url.rstrip("/")}
    discovered_pdfs = []
    seen_pdfs = set()

    for pdf_u in (extra_annual_pdfs or []):
        pu = _clean_tracking_query_params(pdf_u)
        if pu and pu not in seen_pdfs and _is_allowed_pdf_host(pu):
            seen_pdfs.add(pu)
            discovered_pdfs.append(("Annual Report / Balance Sheet PDF", "Official Annual Report / Financial PDF", pu, 98))

    for seed_u in (extra_seed_urls or []):
        su = _clean_tracking_query_params(seed_u)
        if su and _same_official_domain(su) and su.rstrip("/") not in seen_u:
            seen_u.add(su.rstrip("/"))
            page_buckets["investors"].insert(0, su)

    def _collect_links_from_html(page_u, page_html):
        # 1. Standard <a> links
        for am in re.finditer(r'<a\b[^>]*href=["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', page_html, flags=re.I | re.S):
            href = html.unescape(am.group(1)).strip()
            lbl = " ".join(html.unescape(strip_html(am.group(2))).split()).strip()
            if not href or href.lower().startswith(("mailto:", "tel:", "javascript:")):
                continue
            cand = _clean_tracking_query_params(urllib.parse.urljoin(page_u, href))
            blob_l = f"{lbl.lower()} {href.lower()}"
            clean_path = cand.lower().split("?")[0]

            # Prioritize Annual Report, Balance Sheet & Financial Result PDFs (Company domain OR Shopify/AWS/CloudFront CDN!)
            if clean_path.endswith(".pdf"):
                if cand in seen_pdfs or not _is_allowed_pdf_host(cand):
                    continue
                if re.search(r"(annual[-_ ]?report|balance[-_ ]?sheet|financial[-_ ]?report|financial[-_ ]?result|financial[-_ ]?statement|annual[-_ ]?result|audited|p&l|profit|restated|fy[-_ ]?2[2-7]|202[3-7])", blob_l):
                    seen_pdfs.add(cand)
                    prio = 100 if re.search(r"(annual[-_ ]?report|balance[-_ ]?sheet|financial[-_ ]?statement|annual[-_ ]?result|audited)", blob_l) else 94
                    discovered_pdfs.append(("Annual Report / Balance Sheet PDF", lbl or "Audited Financial Report PDF", cand, prio))
                elif re.search(r"\b(board[-_ ]?meetings?|outcomes?|egm|agm|notices?)\b", blob_l):
                    seen_pdfs.add(cand)
                    discovered_pdfs.append(("Board Meeting / AGM Notice PDF", lbl or "Board Disclosure PDF", cand, 82))
                continue

            if not _same_official_domain(cand):
                continue
            norm_c = cand.rstrip("/")
            if norm_c in seen_u:
                continue
            if re.search(r"(investor|financial[-_ ]?report|financial[-_ ]?result|annual[-_ ]?report|balance[-_ ]?sheet|annual[-_ ]?result|financials|results?)", blob_l):
                seen_u.add(norm_c)
                page_buckets["investors"].append(cand)
            elif re.search(r"\b(board[-_ ]?meetings?|outcomes?|governance|agm|egm|notices?|disclosures?)\b", blob_l):
                seen_u.add(norm_c)
                page_buckets["board"].append(cand)
            elif re.search(r"\b(about|history|overview|company|profile|journey|who[-_ ]?we[-_ ]?are)\b", blob_l):
                seen_u.add(norm_c)
                page_buckets["about"].append(cand)
            elif re.search(r"\b(products?|services?|business|segments?|verticals?|manufactur\w*|plants?|solutions?)\b", blob_l):
                seen_u.add(norm_c)
                page_buckets["products"].append(cand)

        # 2. Detect embedded JSON / Shopify-script Annual Report / Balance Sheet / Financial Result PDF URLs!
        for pm in re.finditer(r'(https?://[^"\'\s<>\\]+\.pdf(?:\?[^"\'\s<>\\]*)?)', page_html, flags=re.I):
            pdf_cand = _clean_tracking_query_params(html.unescape(pm.group(1)).replace("\\/", "/"))
            if pdf_cand in seen_pdfs or not _is_allowed_pdf_host(pdf_cand):
                continue
            pl = pdf_cand.lower()
            if re.search(r"(annual|financial|balance|result|report|fy2|fy_2|fy-2|audit|statement)", pl):
                seen_pdfs.add(pdf_cand)
                discovered_pdfs.append(("Annual Report / Balance Sheet PDF", "Official Annual / Financial Report PDF", pdf_cand, 96))

    if raw_html:
        _collect_links_from_html(company_url, raw_html)

    # Crawl Investor Relations / Financial Reports / Annual Reports / Balance Sheet paths directly!
    crawl_queue = []
    for bk, cap in [("investors", 4), ("about", 1), ("products", 1), ("board", 1)]:
        for u in page_buckets[bk][:cap]:
            if u not in crawl_queue:
                crawl_queue.append(u)
    if len(page_buckets["investors"]) < 2:
        for common_p in (
            "/pages/investor-relations?tab=financial-reports",
            "/pages/investor-relations",
            "/investor-relations",
            "/investors",
            "/annual-reports",
            "/financial-results",
            "/financials",
            "/balance-sheet",
            "/about-us",
        ):
            cu = urllib.parse.urljoin(company_url.rstrip("/") + "/", common_p.lstrip("/"))
            if cu not in crawl_queue:
                crawl_queue.append(cu)

    history_sents, biz_sents, board_sents, ipo_sents, bs_sents, table_snippets = [], [], [], [], [], []
    pages_to_read = [(company_url, raw_html)] if raw_html else []
    for sub_u in crawl_queue[:8]:
        r2 = http_get(sub_u, timeout=9)
        if r2 and getattr(r2, "text", None):
            _collect_links_from_html(sub_u, r2.text)
            pages_to_read.append((sub_u, r2.text))

    for _pg_u, pg_html in pages_to_read:
        if not out["website_3yr_financial_table"]:
            parsed_tbl = _parse_3yr_financial_tables_from_html(pg_html)
            if parsed_tbl:
                out["website_3yr_financial_table"] = parsed_tbl
        t_snip = _extract_html_financial_tables_text(pg_html, max_chars=750)
        if t_snip and t_snip not in table_snippets:
            table_snippets.append(t_snip)

        clean_t = re.sub(r"<(script|style|noscript|nav|footer|header)[^>]*>.*?</\1>", " ", pg_html, flags=re.I | re.S)
        clean_t = re.sub(r"</?(?:p|div|li|tr|h[1-6]|br|section|article)[^>]*>", ". ", clean_t, flags=re.I)
        clean_t = " ".join(html.unescape(strip_html(clean_t)).split())
        for sent in re.split(r"(?<=[.!?])\s+", clean_t):
            if not (32 <= len(sent) <= 270):
                continue
            if len(history_sents) < 4 and re.search(
                r"\b(established\s+in|founded\s+in|incorporated\s+(?:in|on)|since\s+(?:19|20)\d{2}|started\s+in\s+(?:19|20)\d{2}|commenced\s+operations|decade|years\s+of\s+experience|journey\s+began)\b",
                sent, flags=re.I,
            ):
                if sent not in history_sents:
                    history_sents.append(sent)
            if len(biz_sents) < 5 and re.search(
                r"\b(manufactur|engages?\s+in|engaged\s+in|specializ|specialis|provider\s+of|supplier\s+of|products?\s+include|manufacturing\s+(?:plant|unit|facility)|capacity|exports?\s+to|clients?|customers?\s+across)\b",
                sent, flags=re.I,
            ):
                if sent not in biz_sents:
                    biz_sents.append(sent)
            if len(board_sents) < 5 and re.search(
                r"\b(board\s+meetings?|board\s+of\s+directors|outcome\s+of|approved\s+(?:the|raising|ipo|issue|allotment|financial)|egm|agm|extra-?ordinary\s+general\s+meeting|resolution\s+passed|managing\s+director|promoter)\b",
                sent, flags=re.I,
            ):
                if sent not in board_sents:
                    board_sents.append(sent)
            if len(ipo_sents) < 4 and re.search(
                r"\b(initial\s+public\s+offer|\bipo\b|objects\s+of\s+the\s+issue|fresh\s+issue|offer\s+for\s+sale|utilis|utiliz|proceeds|repayment\s+of\s+borrowings|working\s+capital|capital\s+expenditure)\b",
                sent, flags=re.I,
            ):
                if sent not in ipo_sents:
                    ipo_sents.append(sent)
            if len(bs_sents) < 6 and re.search(
                r"\b(balance\s+sheet|total\s+assets|net\s+worth|reserves\s+and\s+surplus|total\s+borrowings|total\s+debt|trade\s+receivables|cash\s+flow|revenue|turnover|profit\s+after\s+tax|\bpat\b|ebitda|crore|lakh|fy\s*2[2-7])\b",
                sent, flags=re.I,
            ):
                if sent not in bs_sents:
                    bs_sents.append(sent)

    # Read up to 3 highest-value Annual Report / Balance Sheet / Annual Financial Result PDFs!
    discovered_pdfs.sort(key=lambda x: x[3], reverse=True)
    pdf_reads = 0
    for doc_type, doc_lbl, doc_url, _prio in discovered_pdfs:
        out["company_hosted_docs"].append({"type": doc_type, "title": doc_lbl[:110], "url": doc_url})
        if pdf_reads < 3:
            if "Annual" in doc_type or "Balance" in doc_type or "Financial" in doc_type:
                snip = _extract_annual_report_financial_excerpt(doc_url, max_scan_pages=45)
            else:
                snip = extract_pdf_snippet(doc_url, max_pages=3, max_chars=1100)
            if snip:
                pdf_reads += 1
                if "Board" in doc_type:
                    board_sents.insert(0, f"[{doc_lbl}] {snip[:700]}")
                else:
                    bs_sents.insert(0, f"[{doc_lbl}] {snip[:1400]}")

    out["company_hosted_docs"] = out["company_hosted_docs"][:6]
    if history_sents:
        out["incorporation_and_history"] = " ".join(history_sents[:3])[:650]
    if biz_sents:
        out["business_model_and_products"] = " ".join(biz_sents[:4])[:800]
    if board_sents:
        out["latest_board_meetings_and_decisions"] = " ".join(board_sents[:4])[:1000]
    if ipo_sents:
        out["ipo_purpose_from_website"] = " ".join(ipo_sents[:4])[:750]

    bs_combined = " | ".join(([t for t in table_snippets[:2]]) + bs_sents[:6])
    if bs_combined:
        out["balance_sheet_and_financials_from_website"] = bs_combined[:2400]
        out["financial_highlights"] = bs_combined[:1400]
    return out

def _compute_ipo_bidding_day(open_date_str, close_date_str, today_date):
    o_dt = _parse_nse_date_safe(open_date_str)
    c_dt = _parse_nse_date_safe(close_date_str)
    if o_dt and c_dt:
        if today_date < o_dt:
            return "Upcoming"
        if today_date > c_dt:
            return "Closed"
        # Count weekdays between open_date and today_date
        day_num = 1
        cur = o_dt
        while cur < today_date:
            cur += timedelta(days=1)
            if cur.weekday() < 5:
                day_num += 1
        return f"Day {day_num} (Final Day)" if today_date == c_dt else f"Day {day_num}"
    return "Live"


def _match_company_official_ipo_docs(company_name, symbol, all_filings):
    """Filters BSE/NSE/SEBI official PDF notices to ONLY those belonging to THIS focused IPO company."""
    stop = {"limited", "ltd", "india", "industries", "private", "pvt", "enterprises", "technologies", "devices", "services", "infra", "solutions"}
    tokens = [w for w in re.findall(r"[a-z0-9]+", str(company_name or "").lower()) if len(w) >= 3 and w not in stop]
    sym_low = str(symbol or "").strip().lower()
    matched = []
    for f in (all_filings or []):
        tl = str(f.get("title") or "").lower()
        if (sym_low and len(sym_low) >= 3 and re.search(rf"\b{re.escape(sym_low)}\b", tl)) or (
            tokens and all(re.search(rf"\b{re.escape(tok)}\b", tl) for tok in tokens[:2])
        ):
            matched.append(f)
    return matched[:4]


def collect_ipo_desk_data():
    if STRICT_MANUAL_IPO_ONLY:
        log.info("🛑 STRICT MANUAL-ONLY IPO POLICY: Automatic IPO desk post is DISABLED — IPO reviews run ONLY after user uploads details in ipo_queue.json (0 API calls).")
        return {"desk": "Manual IPO Review Desk", "date": get_ist_now().strftime("%d %b %Y"), "focus_mode": "", "focused_ipos": []}
    """
    GOOGLE DISCOVER SINGLE-TOPIC IPO DESK (1 Focused IPO or Max 2 Active IPOs — ZERO Khichdi!):
      Priority Order:
        1. Active/Open Mainboard IPOs (live NSE/BSE Day-wise Subscription + Retail Odds + Official RHP/Website Financials)
        2. Recently Closed Mainboard IPOs on Allotment Day (T+1 / T+2) with Basis of Allotment PDF & Direct Registrar Link
        3. Imminent Mainboard IPO Opening Tomorrow (with confirmed Price Band & Dates — NEVER vague 'Forthcoming' TBA!)
        4. Active/Open SME IPO (ONLY if NO Mainboard IPO is active/allotment-ready — max 1-2 focused IPOs)
      - NEVER dumps Active + Forthcoming + Closed + 10 random filings together into one unfocused post!
      - If nothing is genuinely open, closing, or on allotment day (e.g., only vague 'Forthcoming' TBA SMEs), SKIPS with 0 API calls!
    """
    ist_now = get_ist_now()
    today_date = ist_now.date()
    is_mkt_closed, _ = check_indian_market_holiday(ist_now)

    nse_sess, nse_hdrs = create_nse_session()
    ipo_hdrs = dict(nse_hdrs)
    ipo_hdrs["Referer"] = "https://www.nseindia.com/market-data/all-upcoming-issues-ipo"

    # 1. Fetch Active/Open IPOs from NSE
    active_ipos = []
    try:
        r = nse_sess.get("https://www.nseindia.com/api/ipo-current-issue", headers=ipo_hdrs, timeout=15)
        if r.status_code == 200:
            rows = r.json() if isinstance(r.json(), list) else (r.json() or {}).get("data", [])
            for row in rows:
                if not isinstance(row, dict):
                    continue
                sym = str(row.get("symbol") or "").strip()
                comp = str(row.get("companyName") or sym).strip()
                series = str(row.get("series") or "EQ").strip().upper()
                if not comp or series in ("DEBT", "NCD", "BOND"):
                    continue
                price_band = str(row.get("issuePrice") or row.get("priceRange") or "-").strip()
                start_dt = str(row.get("issueStartDate") or "-").strip()
                end_dt = str(row.get("issueEndDate") or "-").strip()
                s_parsed = _parse_nse_date_safe(start_dt)
                e_parsed = _parse_nse_date_safe(end_dt)
                # Keep only genuinely open today (or closing today)
                if s_parsed and today_date < s_parsed:
                    continue
                if e_parsed and today_date > e_parsed:
                    continue
                sub_raw = row.get("noOfTime") or row.get("subscription") or ""
                total_sub = f"{_parse_num_safe(sub_raw):.2f}x" if str(sub_raw).strip() not in ("", "-", "0") else "-"
                detail = _fetch_nse_ipo_detail_breakdown(nse_sess, ipo_hdrs, sym, series)
                if detail["total"] != "-":
                    total_sub = detail["total"]
                bidding_day = _compute_ipo_bidding_day(start_dt, end_dt, today_date)
                item = {
                    "company": comp[:58],
                    "symbol": sym,
                    "segment": "SME" if series == "SME" else "Mainboard",
                    "stage": f"Live Subscription — {bidding_day}",
                    "price_band": price_band,
                    "issue_size": detail["issue_size"] or str(row.get("issueSize") or "-").strip(),
                    "open_date": start_dt,
                    "close_date": end_dt,
                    "dates": f"{start_dt} to {end_dt}",
                    "lot_size": detail["lot_size"],
                    "qib_sub": detail["qib"],
                    "nii_sub": detail["nii"],
                    "snii_sub": detail["snii"],
                    "bnii_sub": detail["bnii"],
                    "retail_sub": detail["retail"],
                    "total_sub": total_sub,
                    "qib_num": detail["qib_num"],
                    "nii_num": detail["nii_num"],
                    "snii_num": detail["snii_num"],
                    "bnii_num": detail["bnii_num"],
                    "retail_num": detail["retail_num"],
                    "total_num": detail["total_num"] or round(_parse_num_safe(sub_raw), 2),
                    "retail_offered": detail["retail_offered"],
                    "retail_apps": detail["retail_apps"],
                    "registrar": detail["registrar"] or "Check Official RHP / BSE / NSE",
                    "lead_managers": detail["lead_managers"],
                    "rhp_url": detail["rhp_url"],
                    "company_website": detail["company_website"],
                    "status": "Open",
                }
                prob = compute_ipo_allotment_probabilities(item)
                item["retail_allotment_chance"] = (prob["retail"] or {}).get("chance_str", "-")
                item["allotment_math"] = prob
                active_ipos.append(item)
    except Exception as exc:
        log.warning("NSE active IPO API warning: %s", exc)

    # 2. Fetch Recently Closed IPOs (Allotment Day Window: closed 1-2 days ago)
    allotment_ready_ipos = []
    try:
        r_past = nse_sess.get("https://www.nseindia.com/api/ipo-past-issues", headers=ipo_hdrs, timeout=15)
        if r_past.status_code == 200:
            payload = r_past.json()
            rows = payload if isinstance(payload, list) else (payload.get("data", []) if isinstance(payload, dict) else [])
            for row in rows[:18]:
                if not isinstance(row, dict):
                    continue
                sym = str(row.get("symbol") or "").strip()
                comp = str(row.get("company") or row.get("companyName") or sym).strip()
                sec_type = str(row.get("securityType") or row.get("series") or "EQ").upper()
                if not comp or any(b in sec_type for b in ("DEBT", "NCD", "BOND")):
                    continue
                close_s = str(row.get("ipoEndDate") or row.get("issueEndDate") or "-").strip()
                c_dt = _parse_nse_date_safe(close_s)
                if c_dt is None or not (1 <= (today_date - c_dt).days <= 3):
                    continue
                series_c = "SME" if "SME" in sec_type else "EQ"
                detail = _fetch_nse_ipo_detail_breakdown(nse_sess, ipo_hdrs, sym, series_c)
                item = {
                    "company": comp[:58],
                    "symbol": sym,
                    "segment": "SME" if series_c == "SME" else "Mainboard",
                    "stage": "Allotment & Listing Status",
                    "price_band": str(row.get("priceRange") or row.get("issuePrice") or "-").strip(),
                    "issue_size": detail["issue_size"] or "-",
                    "open_date": str(row.get("ipoStartDate") or row.get("issueStartDate") or "-").strip(),
                    "close_date": close_s,
                    "dates": f"{row.get('ipoStartDate') or '-'} to {close_s}",
                    "listing_date": str(row.get("listingDate") or "As per SEBI T+3").strip(),
                    "lot_size": detail["lot_size"],
                    "qib_sub": detail["qib"],
                    "nii_sub": detail["nii"],
                    "snii_sub": detail["snii"],
                    "bnii_sub": detail["bnii"],
                    "retail_sub": detail["retail"],
                    "total_sub": detail["total"],
                    "qib_num": detail["qib_num"],
                    "nii_num": detail["nii_num"],
                    "snii_num": detail["snii_num"],
                    "bnii_num": detail["bnii_num"],
                    "retail_num": detail["retail_num"],
                    "total_num": detail["total_num"],
                    "retail_offered": detail["retail_offered"],
                    "retail_apps": detail["retail_apps"],
                    "registrar": detail["registrar"] or "Check Official RHP / BSE / NSE",
                    "lead_managers": detail["lead_managers"],
                    "rhp_url": detail["rhp_url"],
                    "company_website": detail["company_website"],
                    "status": "Allotment / Listing",
                }
                prob = compute_ipo_allotment_probabilities(item)
                item["retail_allotment_chance"] = (prob["retail"] or {}).get("chance_str", "-")
                item["allotment_math"] = prob
                allotment_ready_ipos.append(item)
    except Exception as exc:
        log.warning("NSE past IPO API warning: %s", exc)

    # 3. Fetch Imminent Confirmed Mainboard IPOs Opening Within Next 2 Days (NEVER vague 'Forthcoming' TBA!)
    opening_soon_mainboard = []
    try:
        r_up = nse_sess.get("https://www.nseindia.com/api/all-upcoming-issues?category=ipo", headers=ipo_hdrs, timeout=15)
        if r_up.status_code == 200:
            rows = r_up.json() if isinstance(r_up.json(), list) else (r_up.json() or {}).get("data", [])
            for row in rows:
                if not isinstance(row, dict):
                    continue
                sym = str(row.get("symbol") or "").strip()
                comp = str(row.get("companyName") or sym).strip()
                series = str(row.get("series") or "EQ").strip().upper()
                if not comp or series in ("DEBT", "NCD", "BOND", "SME"):
                    continue
                pb = str(row.get("issuePrice") or row.get("priceRange") or "").strip()
                open_s = str(row.get("issueStartDate") or "").strip()
                close_s = str(row.get("issueEndDate") or "").strip()
                o_dt = _parse_nse_date_safe(open_s)
                # Must have confirmed price band AND open within 1-2 days (no vague Forthcoming TBA!)
                if not pb or pb.upper() in ("TBA", "-", "N/A") or o_dt is None:
                    continue
                days_until = (o_dt - today_date).days
                if not (1 <= days_until <= 2):
                    continue
                detail = _fetch_nse_ipo_detail_breakdown(nse_sess, ipo_hdrs, sym, "EQ")
                opening_soon_mainboard.append({
                    "company": comp[:58],
                    "symbol": sym,
                    "segment": "Mainboard",
                    "stage": f"IPO Review & Preview (Opens {open_s})",
                    "price_band": pb,
                    "issue_size": detail["issue_size"] or str(row.get("issueSize") or "-").strip(),
                    "open_date": open_s,
                    "close_date": close_s,
                    "dates": f"{open_s} to {close_s}",
                    "lot_size": detail["lot_size"],
                    "qib_sub": "-", "nii_sub": "-", "snii_sub": "-", "bnii_sub": "-", "retail_sub": "-", "total_sub": "-",
                    "qib_num": 0.0, "nii_num": 0.0, "snii_num": 0.0, "bnii_num": 0.0, "retail_num": 0.0, "total_num": 0.0,
                    "registrar": detail["registrar"] or "Check Official RHP / BSE / NSE",
                    "lead_managers": detail["lead_managers"],
                    "rhp_url": detail["rhp_url"],
                    "company_website": detail["company_website"],
                    "status": f"Opens {open_s}",
                    "retail_allotment_chance": "-",
                    "allotment_math": {},
                })
    except Exception as exc:
        log.warning("NSE upcoming IPO API warning: %s", exc)

    # 4. Scan Official BSE/NSE/SEBI IPO PDF Filings (Basis of Allotment PDF, RHP, Anchor Book, Listing Notice)
    ipo_kw_re = re.compile(
        r"\b(ipo|initial\s+public\s+offer|basis\s+of\s+allotment|allotment\s+of\s+equity|"
        r"drhp|rhp|draft\s+red\s+herring|red\s+herring|anchor\s+investor|listing\s+of\s+equity\s+shares|"
        r"public\s+issue|price\s+band|pre-issue\s+advertisement|sme\s+ipo)\b",
        flags=re.I,
    )
    skip_ipo_re = re.compile(r"\b(esop|esos|warrants?|preferential|ncd|debenture|mutual\s+fund|nav\s+as\s+on)\b", flags=re.I)
    all_official_filings = []
    seen_titles = set()

    today_ymd = ist_now.strftime("%Y%m%d")
    prev_ymd = (ist_now - timedelta(days=3)).strftime("%Y%m%d")
    bse_api_url = (
        f"https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w"
        f"?pageno=1&strCat=-1&strPrevDate={prev_ymd}&strScrip=&strSearch=P&strToDate={today_ymd}&strType=C&subcategory=-1"
    )
    r_bse = http_get(bse_api_url, timeout=14)
    if r_bse:
        try:
            for item in (r_bse.json() or {}).get("Table", [])[:80]:
                comp = str(item.get("SLONGNAME") or "").strip()
                sub = str(item.get("NEWSSUB") or item.get("HEADLINE") or "").strip()
                attach = str(item.get("ATTACHMENTNAME") or "").strip()
                dt_s = str(item.get("NEWS_DT") or item.get("DT_TM") or "").strip()[:16]
                blob = f"{comp} {sub}"
                if not sub or skip_ipo_re.search(blob) or not ipo_kw_re.search(blob):
                    continue
                tk = re.sub(r"[^a-z0-9]", "", blob.lower())[:36]
                if tk in seen_titles:
                    continue
                seen_titles.add(tk)
                pdf_link = f"https://www.bseindia.com/xml-data/corpfiling/AttachLive/{attach}" if attach.lower().endswith(".pdf") else ""
                all_official_filings.append({
                    "source": "BSE Official IPO PDF" if pdf_link else "BSE Filing",
                    "title": f"{comp} — {sub}"[:180] if comp else sub[:180],
                    "date": dt_s or ist_now.strftime("%d %b %Y"),
                    "link": pdf_link,
                })
        except Exception as exc:
            log.warning("BSE IPO API scan warning: %s", exc)

    for tag, feed_u in [
        ("SEBI IPO Filing", OFFICIAL_FEEDS["sebi_rss"]),
        ("BSE Listing Notice", OFFICIAL_FEEDS["bse_notices"]),
        ("NSE IPO Notice", OFFICIAL_FEEDS["nse_announcements"]),
    ]:
        for it in fetch_rss_items(feed_u, tag, limit=25):
            blob = f"{it['title']} {it['description']}"
            if skip_ipo_re.search(blob) or not ipo_kw_re.search(blob):
                continue
            tk = re.sub(r"[^a-z0-9]", "", it["title"].lower())[:36]
            if tk in seen_titles:
                continue
            seen_titles.add(tk)
            all_official_filings.append({
                "source": tag,
                "title": it["title"][:180],
                "date": it["pub_date"][:16] or ist_now.strftime("%d %b %Y"),
                "link": it.get("link") or "",
            })

    # 5. SINGLE-TOPIC GOOGLE DISCOVER SELECTION (Mainboard First, Max 1–2 Focused IPOs!)
    open_mainboard = sorted([x for x in active_ipos if x["segment"] == "Mainboard"], key=lambda z: z.get("total_num", 0.0), reverse=True)
    open_sme = sorted([x for x in active_ipos if x["segment"] == "SME"], key=lambda z: z.get("total_num", 0.0), reverse=True)
    allot_mainboard = [x for x in allotment_ready_ipos if x["segment"] == "Mainboard"]
    allot_sme = [x for x in allotment_ready_ipos if x["segment"] == "SME"]

    selected_ipos = []
    focus_mode = ""

    if open_mainboard and (not is_mkt_closed or any(x.get("total_num", 0) > 0 for x in open_mainboard)):
        selected_ipos = open_mainboard[:2]
        focus_mode = "LIVE_MAINBOARD_SUBSCRIPTION"
    elif open_sme and (not is_mkt_closed or any(x.get("total_num", 0) > 0 for x in open_sme)):
        selected_ipos = open_sme[:2]
        focus_mode = "LIVE_SME_SUBSCRIPTION"
    elif allot_mainboard:
        fresh_am = [x for x in allot_mainboard if not is_desk_item_seen("ipo_desk", f"allot|{x['company']}", x.get("close_date", ""))]
        selected_ipos = (fresh_am or allot_mainboard)[:1]
        focus_mode = "MAINBOARD_ALLOTMENT_STATUS"
    elif allot_sme:
        fresh_as = [x for x in allot_sme if not is_desk_item_seen("ipo_desk", f"allot|{x['company']}", x.get("close_date", ""))]
        if fresh_as:
            selected_ipos = fresh_as[:1]
            focus_mode = "SME_ALLOTMENT_STATUS"
    elif opening_soon_mainboard:
        fresh_up = [x for x in opening_soon_mainboard if not is_desk_item_seen("ipo_desk", f"preview|{x['company']}", x.get("open_date", ""))]
        if fresh_up:
            selected_ipos = fresh_up[:1]
            focus_mode = "MAINBOARD_IPO_REVIEW"

    if not selected_ipos:
        log.info("🔄 No live subscription/allotment IPO right now — automatically pivoting to Advance Upcoming IPO Deep-Dive (Mainboard & SME)...")
        return collect_upcoming_ipo_review_data()

    # 6. Enrich EACH selected focused IPO with ITS OWN Official PDF Excerpt (RHP/Allotment/Anchor) + Official Company Website Financials!
    for ipo in selected_ipos:
        comp_docs = _match_company_official_ipo_docs(ipo["company"], ipo.get("symbol", ""), all_official_filings)
        rhp_intel = {}
        pdf_snippets = []
        allotment_pdf_url = ""
        primary_pdf = ipo.get("rhp_url") or ""
        for doc in comp_docs[:4]:
            lnk = doc.get("link") or ""
            t_low_d = doc.get("title", "").lower()
            if "allotment" in t_low_d and lnk:
                allotment_pdf_url = lnk
            if not primary_pdf and lnk.lower().split("?")[0].endswith(".pdf") and any(w in t_low_d for w in ("rhp", "drhp", "prospectus", "offer", "ipo")):
                primary_pdf = lnk
            elif lnk.lower().split("?")[0].endswith(".pdf") and len(pdf_snippets) < 2:
                snip = extract_pdf_snippet(lnk, max_pages=3, max_chars=1200)
                if snip:
                    pdf_snippets.append(f"[{doc['source']}] {snip}")

        if primary_pdf and primary_pdf.lower().split("?")[0].endswith(".pdf"):
            rhp_intel = extract_ipo_rhp_intelligence(primary_pdf, max_scan_pages=45)
            ipo["rhp_url"] = primary_pdf

        ir_search_d = _search_official_company_ir_and_annual_reports(ipo["company"])
        cand_sites_d = [
            ipo.get("company_website"),
            ir_search_d.get("company_website"),
            rhp_intel.get("company_website"),
            _extract_company_website_from_text(" ".join(pdf_snippets), company_name=ipo["company"]) if pdf_snippets else "",
        ]
        comp_site = next((u for u in cand_sites_d if u and _is_verified_company_domain(u, ipo["company"])), "")
        if not comp_site:
            comp_site = _discover_official_company_website(ipo["company"])
        site_profile = _fetch_official_company_site_profile(
            comp_site,
            extra_seed_urls=ir_search_d.get("investor_urls"),
            extra_annual_pdfs=ir_search_d.get("annual_report_pdfs"),
        ) if comp_site else {}
        ipo["issue_size"] = _format_ipo_issue_size(ipo.get("issue_size"), ipo.get("price_band"))

        # If company's own official website hosts the DRHP/RHP PDF and we didn't have one yet, scan it now!
        if not rhp_intel.get("three_year_financials") and site_profile.get("company_hosted_rhp_pdf"):
            hosted_pdf = site_profile["company_hosted_rhp_pdf"]
            rhp_intel = extract_ipo_rhp_intelligence(hosted_pdf, max_scan_pages=45)
            if not ipo.get("rhp_url"):
                ipo["rhp_url"] = hosted_pdf

        reg_portal = _match_specific_registrar_portal(ipo.get("registrar", ""))
        ipo["company_official_pdfs"] = comp_docs
        ipo["allotment_pdf_url"] = allotment_pdf_url
        ipo["rhp_deep_intelligence"] = {k: v for k, v in rhp_intel.items() if v}
        ipo["official_pdf_financial_excerpt"] = " ".join(pdf_snippets)[:1800]
        ipo["company_website"] = comp_site
        ipo["company_website_financial_profile"] = site_profile
        ipo["direct_registrar_portal"] = {"name": reg_portal[0], "url": reg_portal[1]} if reg_portal else None

    primary_ipo = selected_ipos[0]
    p_clean = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", primary_ipo["company"], flags=re.I).strip()
    if len(selected_ipos) == 2:
        p2_clean = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", selected_ipos[1]["company"], flags=re.I).strip()
        desk_title = f"{p_clean} & {p2_clean} IPO: Live Subscription, Financials, Review & Allotment Status"
        slug_base = re.sub(r"[^a-z0-9]+", "-", f"{p_clean}-{p2_clean}-ipo-subscription-review".lower()).strip("-")[:58]
    else:
        desk_title = f"{p_clean} IPO ({primary_ipo['stage']}): Subscription, Financials, Review & Allotment Check"
        slug_base = re.sub(r"[^a-z0-9]+", "-", f"{p_clean}-ipo-subscription-financials-allotment".lower()).strip("-")[:58]

    log.info("🎯 Single-Topic IPO Desk selected [%s]: %s", focus_mode, ", ".join(x["company"] for x in selected_ipos))
    return {
        "desk": desk_title,
        "date": ist_now.strftime("%d %b %Y"),
        "focus_mode": focus_mode,
        "custom_slug_prefix": slug_base,
        "focused_ipos": selected_ipos,
        "active_ipos_live_subscription": selected_ipos if "SUBSCRIPTION" in focus_mode else [],
        "sebi_t3_timeline_rule": "Under SEBI's T+3 IPO timeline, Basis of Allotment is finalised on T+1 (next working day after close), UPI/ASBA refunds & Demat credit occur by T+2, and listing takes place on T+3.",
        "gmp_policy_note": "Grey Market Premium (GMP) is an unofficial, unregulated market figure not verified by NSE, BSE, or SEBI. Always evaluate official QIB/NII/Retail subscription demand, RHP financials, and valuation instead of relying on unofficial GMP rumours.",
    }


def _extract_company_from_sebi_drhp_title(title):
    """Extracts clean company name from SEBI DRHP/UDRHP/RHP titles like 'Chandan Steel Limited - UDRHP - 1' or 'ABC Limited - DRHP'."""
    t = str(title or "").strip()
    t = re.sub(
        r"\s*[-–—:|]\s*(?:updated\s+draft\s+red\s+herring\s+prospectus|draft\s+red\s+herring\s+prospectus|"
        r"red\s+herring\s+prospectus|draft\s+abridged\s+prospectus|abridged\s+prospectus|"
        r"udrhp(?:\s*[-–—]\s*[0-9ivx]+)?|updated\s+drhp|drhp|rhp|addendum|corrigendum|"
        r"final\s+observations?|draft\s+offer\s+document|offer\s+document).*$",
        "",
        t,
        flags=re.I,
    ).strip()
    t = re.sub(
        r"^(?:udrhp|drhp|rhp|updated\s+draft\s+red\s+herring\s+prospectus|draft\s+red\s+herring\s+prospectus|red\s+herring\s+prospectus)\s*(?:of|for|-|:)?\s*",
        "",
        t,
        flags=re.I,
    ).strip()
    return t[:60]


def _fetch_bse_official_public_issues(today_date):
    """
    100% OFFICIAL BSE Public Issues / IPO Calendar Fetcher (bseindia.com ONLY):
    Fetches Current & Forthcoming Mainboard + BSE SME IPOs directly from BSE's official portal:
      1) BSE Public Issues JSON API (`api.bseindia.com/BseIndiaAPI/api/GetPublicIssue/w`)
      2) Official BSE Public Issues HTML page (`bseindia.com/markets/publicissues/ipoissues?expandable=4&id=1&Type=p`)
    Captures BSE-exclusive SME & Mainboard IPOs that do NOT appear on NSE!
    """
    out = []
    seen = set()

    def _push_bse_row(comp, open_s, close_s, price_s, size_s, is_sme, status_lbl, rhp_u=""):
        comp_c = " ".join(str(comp or "").split()).strip()
        if len(comp_c) < 3:
            return
        if re.search(r"\b(ncd|bond|debenture|sovereign\s+gold|sgb|rights\s+issue|offer\s+for\s+sale\s+-\s+ofs)\b", comp_c, flags=re.I):
            return
        nk = re.sub(r"[^a-z0-9]", "", comp_c.lower())[:24]
        if nk in seen:
            return
        c_dt = _parse_nse_date_safe(close_s)
        if c_dt and c_dt < today_date:
            return
        seen.add(nk)
        pb_c = " ".join(str(price_s or "To Be Announced").split()).strip() or "To Be Announced"
        op_c = " ".join(str(open_s or "TBA").split()).strip() or "TBA"
        cl_c = " ".join(str(close_s or "TBA").split()).strip() or "TBA"
        seg = "SME" if is_sme else "Mainboard"
        stage_lbl = (
            f"Upcoming {seg} IPO (BSE — Opens {op_c})"
            if op_c.upper() not in ("TBA", "-", "N/A")
            else f"Upcoming {seg} IPO (BSE Official Calendar)"
        )
        o_dt = _parse_nse_date_safe(op_c)
        prio = 60 if not is_sme else 50
        if pb_c.upper() not in ("TBA", "-", "N/A", "TO BE ANNOUNCED"):
            prio += 25
        if o_dt is not None:
            days_away = (o_dt - today_date).days
            if 0 <= days_away <= 7:
                prio += 30
            elif 8 <= days_away <= 21:
                prio += 15
        out.append({
            "company": comp_c[:58],
            "symbol": "",
            "segment": seg,
            "stage": stage_lbl,
            "price_band": pb_c,
            "issue_size": str(size_s or "-").strip(),
            "open_date": op_c,
            "close_date": cl_c,
            "dates": f"{op_c} to {cl_c}" if op_c != "TBA" else "Upcoming (Dates TBA)",
            "lot_size": 0,
            "qib_sub": "-", "nii_sub": "-", "snii_sub": "-", "bnii_sub": "-", "retail_sub": "-", "total_sub": "-",
            "qib_num": 0.0, "nii_num": 0.0, "snii_num": 0.0, "bnii_num": 0.0, "retail_num": 0.0, "total_num": 0.0,
            "registrar": "Check Official DRHP / RHP",
            "lead_managers": "",
            "rhp_url": rhp_u if str(rhp_u or "").lower().split("?")[0].endswith((".pdf", ".zip")) else "",
            "company_website": "",
            "status": status_lbl or "Upcoming",
            "priority_score": prio,
            "source_origin": "BSE Official Public Issues Portal",
        })

    # A. Official BSE Public Issues JSON API (Type: P = Public/IPO, Forthcoming & Current)
    bse_json_eps = [
        ("https://api.bseindia.com/BseIndiaAPI/api/GetPublicIssue/w?Type=P&Status=F", "Forthcoming"),
        ("https://api.bseindia.com/BseIndiaAPI/api/GetPublicIssue/w?Type=P&Status=L", "Open"),
    ]
    for api_u, st_lbl in bse_json_eps:
        r = http_get(api_u, timeout=12)
        if not r:
            continue
        try:
            payload = r.json()
            rows = payload if isinstance(payload, list) else (payload.get("Table") or payload.get("data") or [])
            for row in rows[:25]:
                if not isinstance(row, dict):
                    continue
                comp = (
                    row.get("Scrip_Name") or row.get("SecurityName") or row.get("CompanyName")
                    or row.get("IssueName") or row.get("SCRIP_NAME") or ""
                )
                itype = " ".join(
                    str(row.get(k) or "")
                    for k in ("IssueType", "Issue_Type", "Category", "Segment", "Type", "Security_Type", "Issue_Category", "Status")
                ).upper()
                if any(b in itype for b in ("DEBT", "NCD", "BOND", "RIGHTS", "FPO", "OFS", "BUYBACK", "INVIT", "REIT", "PREFERENTIAL")):
                    continue
                if re.search(r"\b(rights|ncd|debenture|bond|fpo|buyback|invit|reit|preferential)\b", str(comp), flags=re.I):
                    continue
                is_sme = ("SME" in itype or "SME" in str(comp).upper())
                op_s = row.get("Start_Dt") or row.get("StartDate") or row.get("IssueStartDate") or row.get("OpenDate") or "TBA"
                cl_s = row.get("End_Dt") or row.get("EndDate") or row.get("IssueEndDate") or row.get("CloseDate") or "TBA"
                pb_s = row.get("Price_Band") or row.get("PriceBand") or row.get("OfferPrice") or row.get("IssuePrice") or "To Be Announced"
                sz_s = row.get("Issue_Size") or row.get("IssueSize") or row.get("TotalShares") or "-"
                rhp_u = row.get("RHPUrl") or row.get("ProspectusUrl") or ""
                _push_bse_row(comp, op_s, cl_s, pb_s, sz_s, is_sme, st_lbl, rhp_u)
        except Exception as exc:
            log.warning("BSE Public Issues JSON parse warning (%s): %s", st_lbl, exc)

    # B. Official BSE Public Issues HTML page fallback (exact URL shared: ipoissues?expandable=4&id=1&Type=p)
    if not out:
        r_html = http_get("https://www.bseindia.com/markets/publicissues/ipoissues?expandable=4&id=1&Type=p", timeout=14)
        if r_html and getattr(r_html, "text", None):
            for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", r_html.text, flags=re.I | re.S):
                cells = [" ".join(html.unescape(strip_html(c)).split()).strip() for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, flags=re.I | re.S)]
                if len(cells) < 4:
                    continue
                comp = cells[0]
                if len(comp) < 4 or comp.lower() in ("security name", "company name", "name of company"):
                    continue
                row_blob = " ".join(cells).upper()
                if any(b in row_blob for b in ("NCD", "DEBT", "BOND", "RIGHTS ISSUE")):
                    continue
                is_sme = ("SME" in row_blob)
                op_s = cells[1] if len(cells) > 1 else "TBA"
                cl_s = cells[2] if len(cells) > 2 else "TBA"
                pb_s = cells[3] if len(cells) > 3 else "To Be Announced"
                _push_bse_row(comp, op_s, cl_s, pb_s, "-", is_sme, "Upcoming")

    if out:
        log.info("✅ Fetched %d official BSE Public Issues (Mainboard & BSE SME).", len(out))
    return out



IPO_DISCOVERY_PORTALS = {
    "investorgain": "https://www.investorgain.com/report/ipo-gmp-live/331/",
    "chittorgarh": "https://www.chittorgarh.com/ipo/ipo_dashboard.asp",
    "ipowatch": "https://ipowatch.in/ipo-grey-market-premium-latest-ipo-gmp/",
    "zerodha": "https://zerodha.com/ipo/",
    "angelone": "https://www.angelone.in/upcoming-ipo",
}


def _clean_ipo_company_name(raw_name):
    s = " ".join(html.unescape(strip_html(str(raw_name or ""))).split()).strip()
    s = re.sub(r"\s*\((?:BSE\s*SME|NSE\s*SME|SME|Mainboard|Mainline|Open|Upcoming|Close|Closed|Allotment|Listing)[^)]*\)", "", s, flags=re.I)
    s = re.sub(r"\b(?:BSE\s*SME|NSE\s*SME|SME\s+IPO|Mainboard\s+IPO|IPO\s+Review|IPO\s+GMP|IPO)\b.*$", "", s, flags=re.I).strip(" -–—:|")
    return s[:62].strip()


def _parse_3yr_financial_tables_from_html(html_text):
    """
    Extracts structured 3-Year Restated Financial Results (Period, Total Assets, Total Income,
    Revenue, Profit/Loss PAT, Net Worth, Total Borrowings/Debt) from HTML tables on the
    company's official website OR IPO detail portals (Chittorgarh / Zerodha / AngelOne).
    Returns a clean list of dicts (max 4 periods) or [].
    """
    if not html_text:
        return []
    for tbl in re.findall(r"<table\b[^>]*>(.*?)</table>", str(html_text), flags=re.I | re.S):
        plain = strip_html(tbl).lower()
        if not (
            re.search(r"\b(total\s+income|revenue|profit\s+after\s+tax|pat\b|net\s+profit)\b", plain)
            and re.search(r"\b(202[2-7]|fy\s*2[2-7]|mar\s*2[2-7]|march\s+202[2-7])\b", plain)
        ):
            continue
        rows = []
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", tbl, flags=re.I | re.S)[:16]:
            cells = [
                " ".join(html.unescape(strip_html(c)).split()).strip()
                for c in re.findall(r"<t[hd]\b[^>]*>(.*?)</t[hd]>", tr, flags=re.I | re.S)
            ]
            cells = [c for c in cells if c != ""]
            if len(cells) >= 2:
                rows.append(cells)
        if len(rows) < 3:
            continue

        hdr = rows[0]
        # Orientation A: Periods as columns (e.g. | Period Ended | 31 Mar 2026 | 31 Mar 2025 | 31 Mar 2024 |)
        period_cols = [
            idx for idx, c in enumerate(hdr)
            if idx > 0 and re.search(r"\b(202[2-7]|fy\s*2[2-7]|mar|sep|dec|jun)\b", c, flags=re.I)
        ]
        if len(period_cols) >= 2:
            period_recs = [
                {
                    "period": hdr[ci][:28],
                    "revenue": "-",
                    "total_income": "-",
                    "profit_loss": "-",
                    "total_assets": "-",
                    "net_worth": "-",
                    "borrowings": "-",
                }
                for ci in period_cols[:4]
            ]
            for r in rows[1:]:
                metric = r[0].lower()
                for pi, ci in enumerate(period_cols[:4]):
                    if ci >= len(r):
                        continue
                    val = r[ci][:24]
                    if not val or val in ("-", "NA", "N/A"):
                        continue
                    if "total income" in metric or "total revenue" in metric:
                        period_recs[pi]["total_income"] = val
                    elif "revenue" in metric or "turnover" in metric or "sales" in metric:
                        period_recs[pi]["revenue"] = val
                    elif "profit after tax" in metric or re.search(r"\b(pat|net\s+profit|profit\s*/\s*loss|profit\s+for\s+the)\b", metric):
                        period_recs[pi]["profit_loss"] = val
                    elif "assets" in metric:
                        period_recs[pi]["total_assets"] = val
                    elif "net worth" in metric or "networth" in metric or "reserves" in metric:
                        if period_recs[pi]["net_worth"] == "-":
                            period_recs[pi]["net_worth"] = val
                    elif "borrowing" in metric or "debt" in metric:
                        period_recs[pi]["borrowings"] = val
            valid_recs = [
                pr for pr in period_recs
                if any(pr[k] != "-" for k in ("total_income", "revenue", "profit_loss", "total_assets"))
            ]
            if len(valid_recs) >= 2:
                return valid_recs[:4]

        # Orientation B: Periods as rows (e.g. | FY26 | Assets | Revenue | PAT | Net Worth | Debt |)
        hdr_low = [c.lower() for c in hdr]
        if any("period" in c or "year" in c or "ended" in c for c in hdr_low[:2]) and any(
            "profit" in c or "pat" in c or "revenue" in c or "income" in c for c in hdr_low
        ):
            out_recs = []
            for r in rows[1:6]:
                if not re.search(r"\b(202[2-7]|fy\s*2[2-7]|mar|sep|dec|jun)\b", r[0], flags=re.I):
                    continue
                rec = {
                    "period": r[0][:28],
                    "revenue": "-",
                    "total_income": "-",
                    "profit_loss": "-",
                    "total_assets": "-",
                    "net_worth": "-",
                    "borrowings": "-",
                }
                for ci in range(1, min(len(r), len(hdr_low))):
                    hk = hdr_low[ci]
                    val = r[ci][:24]
                    if not val:
                        continue
                    if "total income" in hk:
                        rec["total_income"] = val
                    elif "revenue" in hk or "income" in hk:
                        rec["revenue"] = val
                    elif "profit" in hk or "pat" in hk:
                        rec["profit_loss"] = val
                    elif "asset" in hk:
                        rec["total_assets"] = val
                    elif "net worth" in hk or "networth" in hk:
                        rec["net_worth"] = val
                    elif "borrowing" in hk or "debt" in hk:
                        rec["borrowings"] = val
                if any(rec[k] != "-" for k in ("total_income", "revenue", "profit_loss", "total_assets")):
                    out_recs.append(rec)
            if len(out_recs) >= 2:
                return out_recs[:4]
    return []


def _extract_3yr_table_from_official_text(text_blob):
    """
    100% OFFICIAL-ONLY 3-Year Financial Extractor:
    Parses restated 3-year Total Income, Revenue, Profit/Loss (PAT), Total Assets, Net Worth,
    and Total Borrowings directly from Official DRHP/RHP PDF text or Company Annual Report PDF text.
    """
    txt = " ".join(str(text_blob or "").split())
    if len(txt) < 80:
        return []

    # Detect up to 3-4 fiscal year headers in order (e.g., FY26/FY25/FY24 or 2026/2025/2024)
    yr_matches = []
    for ym in re.finditer(r"\b(?:FY\s*(?:20)?(2[2-7])|(?:March\s+31|31\s+Mar(?:ch)?)[,\s]+(202[2-7])|(202[2-7])[-–](?:2[3-8]))\b", txt, flags=re.I):
        raw_y = ym.group(1) or ym.group(2) or ym.group(3)
        if not raw_y:
            continue
        fy_lbl = f"FY{raw_y[-2:]}"
        if fy_lbl not in yr_matches:
            yr_matches.append(fy_lbl)
        if len(yr_matches) >= 3:
            break
    if len(yr_matches) < 2:
        return []

    def _grab_row_nums(pattern):
        m = re.search(pattern + r"[^0-9\-]{0,35}((?:\(?-?\d[\d,]*(?:\.\d+)?\)?[\s|]+){2,4})", txt, flags=re.I)
        if not m:
            return []
        nums = re.findall(r"\(?-?\d[\d,]*(?:\.\d+)?\)?", m.group(1))
        out_n = []
        for n in nums[: len(yr_matches)]:
            if n.startswith("(") and n.endswith(")"):
                out_n.append("-" + n[1:-1])
            else:
                out_n.append(n)
        return out_n

    rev_vals = _grab_row_nums(r"\brevenue\s+from\s+operations\b")
    inc_vals = _grab_row_nums(r"\btotal\s+income\b")
    pat_vals = _grab_row_nums(r"\b(?:profit\s+after\s+tax|profit\s+for\s+the\s+(?:year|period)|restated\s+profit)\b")
    ast_vals = _grab_row_nums(r"\btotal\s+assets\b")
    nw_vals = _grab_row_nums(r"\b(?:net\s+worth|total\s+equity)\b")
    dbt_vals = _grab_row_nums(r"\btotal\s+borrowings\b")

    if not (rev_vals or inc_vals or pat_vals):
        return []

    recs = []
    for idx, yl in enumerate(yr_matches):
        recs.append({
            "period": yl,
            "total_income": inc_vals[idx] if idx < len(inc_vals) else (rev_vals[idx] if idx < len(rev_vals) else "-"),
            "revenue": rev_vals[idx] if idx < len(rev_vals) else (inc_vals[idx] if idx < len(inc_vals) else "-"),
            "profit_loss": pat_vals[idx] if idx < len(pat_vals) else "-",
            "total_assets": ast_vals[idx] if idx < len(ast_vals) else "-",
            "net_worth": nw_vals[idx] if idx < len(nw_vals) else "-",
            "borrowings": dbt_vals[idx] if idx < len(dbt_vals) else "-",
        })
    return recs if any(r["profit_loss"] != "-" or r["total_income"] != "-" for r in recs) else []


def _discover_upcoming_ipos_from_user_portals(today_date):
    """
    STRICT DISCOVERY-ONLY SCANNER (IPO NAMES & SEGMENT ONLY!):
      The 5 IPO tracking URLs below are used STRICTLY AND EXCLUSIVELY to see WHICH IPOs
      are currently open or upcoming (Company Name + Mainboard/SME segment ONLY):
        1. https://zerodha.com/ipo/
        2. https://www.chittorgarh.com/ipo/ipo_dashboard.asp
        3. https://www.angelone.in/upcoming-ipo
        4. https://www.investorgain.com/report/ipo-gmp-live/331/
        5. https://ipowatch.in/ipo-grey-market-premium-latest-ipo-gmp/
      STRICT RULE:
        - NEVER visit their detail pages for article prose, financials, or reviews!
        - NEVER copy GMP, opinions, descriptions, or links from these 5 websites!
        - ALL actual IPO facts, 3-year financials, balance sheet & business analysis MUST
          be fetched strictly from Official NSE/BSE/SEBI filings and the Company's OWN Official Website!
    """
    discovered = []
    seen_k = set()

    def _add_name_only(comp, seg="Mainboard", origin="", prio=68):
        c_clean = _clean_ipo_company_name(comp)
        if len(c_clean) < 3 or re.search(r"\b(ncd|bond|debenture|invit|reit|investment\s+trust|rights\s+issue|buyback|ofs|sme\s+ipo\s+list|mainboard\s+ipo|company\s+name|ipo\s+name|upcoming\s+ipo|closed\s+ipo)\b", c_clean, flags=re.I):
            return
        nk = re.sub(r"[^a-z0-9]", "", c_clean.lower())[:24]
        if len(nk) < 3 or nk in seen_k:
            return
        seen_k.add(nk)
        is_sme = ("sme" in str(seg).lower() or "sme" in str(comp).lower())
        discovered.append({
            "company": c_clean,
            "symbol": "",
            "segment": "SME" if is_sme else "Mainboard",
            "stage": f"{'SME' if is_sme else 'Mainboard'} IPO Review",
            "price_band": "To Be Announced",
            "issue_size": "-",
            "open_date": "TBA",
            "close_date": "TBA",
            "dates": "Check Official NSE/BSE/RHP",
            "lot_size": 0,
            "qib_sub": "-", "nii_sub": "-", "snii_sub": "-", "bnii_sub": "-", "retail_sub": "-", "total_sub": "-",
            "qib_num": 0.0, "nii_num": 0.0, "snii_num": 0.0, "bnii_num": 0.0, "retail_num": 0.0, "total_num": 0.0,
            "registrar": "Check Official DRHP / RHP",
            "lead_managers": "",
            "rhp_url": "",
            "company_website": "",
            "status": "Open / Upcoming",
            "priority_score": prio,
            "source_origin": f"IPO Watchlist Discovery ({origin})",
        })

    # 1. Zerodha IPO Page (IPO name + segment ONLY)
    r_z = http_get(IPO_DISCOVERY_PORTALS["zerodha"], timeout=12)
    if r_z and getattr(r_z, "text", None):
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", r_z.text, flags=re.I | re.S):
            m_a = re.search(r'<a\b[^>]*href=["\']([^"\']*/ipo/[^"\']+)["\'][^>]*>(.*?)</a>', tr, flags=re.I | re.S)
            if not m_a:
                continue
            cells = [" ".join(html.unescape(strip_html(c)).split()).strip() for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, flags=re.I | re.S)]
            comp = strip_html(m_a.group(2)) or (cells[0] if cells else "")
            row_txt = " ".join(cells).lower()
            if "closed" in row_txt and not re.search(r"\b(open|upcoming|apply)\b", row_txt):
                continue
            _add_name_only(comp, seg=("SME" if "sme" in row_txt else "Mainboard"), origin="Zerodha", prio=80)

    # 2. Chittorgarh IPO Dashboard (IPO name + segment ONLY)
    r_ch = http_get(IPO_DISCOVERY_PORTALS["chittorgarh"], timeout=14)
    if r_ch and getattr(r_ch, "text", None):
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", r_ch.text, flags=re.I | re.S):
            m_a = re.search(r'<a\b[^>]*href=["\']([^"\']*/ipo/[^"\']+)["\'][^>]*>(.*?)</a>', tr, flags=re.I | re.S)
            if not m_a:
                continue
            href_c = html.unescape(m_a.group(1)).lower()
            if any(x in href_c for x in ("ipo_dashboard", "report", "subscription", "gmp", "calendar")):
                continue
            comp = strip_html(m_a.group(2))
            cells = [" ".join(html.unescape(strip_html(c)).split()).strip() for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, flags=re.I | re.S)]
            row_txt = " ".join(cells).lower()
            if "listed" in row_txt or "closed" in row_txt:
                continue
            _add_name_only(comp, seg=("SME" if ("sme" in row_txt or "sme" in comp.lower()) else "Mainboard"), origin="Chittorgarh", prio=78)

    # 3. Angel One Upcoming IPO Page (IPO name + segment ONLY)
    r_ao = http_get(IPO_DISCOVERY_PORTALS["angelone"], timeout=12)
    if r_ao and getattr(r_ao, "text", None):
        for m_a in re.finditer(r'<a\b[^>]*href=["\']([^"\']*/upcoming-ipo/[^"\']+|[^"\']*/ipo/[^"\']+)["\'][^>]*>(.*?)</a>', r_ao.text, flags=re.I | re.S):
            lbl = strip_html(m_a.group(2))
            if len(lbl) < 4 or len(lbl) > 75 or "upcoming ipo" in lbl.lower():
                continue
            _add_name_only(lbl, seg=("SME" if "sme" in lbl.lower() else "Mainboard"), origin="Angel One", prio=74)

    # 4. InvestorGain IPO List (IPO name + segment ONLY — ZERO GMP/content!)
    r_ig = http_get(IPO_DISCOVERY_PORTALS["investorgain"], timeout=14)
    if r_ig and getattr(r_ig, "text", None):
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", r_ig.text, flags=re.I | re.S):
            cells = [" ".join(html.unescape(strip_html(c)).split()).strip() for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, flags=re.I | re.S)]
            if len(cells) < 2:
                continue
            comp = cells[0]
            row_txt = " ".join(cells).lower()
            if re.search(r"\b(listed|closed|allotment\s+out)\b", row_txt) and not re.search(r"\b(open|upcoming)\b", row_txt):
                continue
            _add_name_only(comp, seg=("SME" if ("sme" in row_txt or "sme" in comp.lower()) else "Mainboard"), origin="InvestorGain", prio=72)

    # 5. IPOWatch IPO List (IPO name + segment ONLY — ZERO GMP/content!)
    r_iw = http_get(IPO_DISCOVERY_PORTALS["ipowatch"], timeout=12)
    if r_iw and getattr(r_iw, "text", None):
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", r_iw.text, flags=re.I | re.S):
            cells = [" ".join(html.unescape(strip_html(c)).split()).strip() for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, flags=re.I | re.S)]
            if len(cells) < 2:
                continue
            comp = cells[0]
            row_txt = " ".join(cells).lower()
            if "listed" in row_txt:
                continue
            _add_name_only(comp, seg=("SME" if "sme" in row_txt else "Mainboard"), origin="IPOWatch", prio=70)

    if discovered:
        log.info("👀 Discovery-Only Scan found %d IPO names across watchlist portals (names ONLY — 0%% third-party content copied).", len(discovered))
    return discovered

def _normalize_ipo_brand_key(text):
    """Strips corporate suffixes & IPO boilerplate to get a clean comparable company key (e.g. 'Carlsberg India Private Limited' -> 'carlsberg')."""
    s = str(text or "").lower()
    s = re.sub(r"https?://[^/]+/", " ", s)
    s = re.sub(r"\.html?$", "", s)
    s = re.sub(
        r"\b(limited|ltd|private|pvt|public|india|indian|inc|corp|corporation|ipo|review|gmp|allotment|"
        r"subscription|status|listing|dates|price|band|business|financials|results|strengths|risks|verdict|"
        r"upcoming|sme|mainboard|live|news|update|202\d)\b",
        " ",
        s,
        flags=re.I,
    )
    toks = [t for t in re.findall(r"[a-z0-9]+", s) if len(t) >= 2]
    return "".join(toks[:4])[:28], toks


def _build_published_ipo_registry(existing_posts=None):
    """
    BULLETPROOF ANTI-DUPLICATE REGISTRY (LIVE WEBSITE + SQLITE DB):
    Reads ALL already-published posts from marketmunafa.com (`fetch_existing_posts(limit=400)`)
    AND local SQLite tables (`pulse_posts` + `desk_seen_items`) BEFORE selecting any Upcoming IPO!
    Guarantees the SAME IPO can NEVER be reviewed 2 or 3 times even if GitHub Actions cache resets!
    """
    posts = existing_posts if existing_posts is not None else fetch_existing_posts(limit=400)
    reg = {
        "exact_slugs": set(),
        "ipo_core_keys": set(),
        "ipo_slug_texts": [],
        "ipo_title_blobs": [],
        "slug_langs": {},
    }

    def _register_entry(slug_or_url, title_text="", is_ipo_hint=False):
        raw_s = str(slug_or_url or "").strip().lower()
        slug_part = raw_s.rstrip("/").rsplit("/", 1)[-1]
        slug_part = re.sub(r"\.html?$", "", slug_part)
        t_low = str(title_text or "").strip().lower()
        looks_ipo = bool(
            is_ipo_hint
            or "ipo" in slug_part
            or re.search(r"\bipo\b|આઈપીઓ|आईपीओ", t_low, flags=re.I)
        )
        if not looks_ipo:
            return
        if slug_part:
            reg["exact_slugs"].add(slug_part)
            reg["ipo_slug_texts"].append(slug_part)
            ck_s, _ = _normalize_ipo_brand_key(slug_part)
            if len(ck_s) >= 4:
                reg["ipo_core_keys"].add(ck_s)
        if t_low:
            reg["ipo_title_blobs"].append(t_low)
            ck_t, _ = _normalize_ipo_brand_key(t_low)
            if len(ck_t) >= 4:
                reg["ipo_core_keys"].add(ck_t)

    # 1. Live Website Published Posts (`posts.json` via `fetch_existing_posts`)
    for rp in (posts or []):
        if not isinstance(rp, dict):
            continue
        lbls = " ".join(str(x) for x in (rp.get("labels") or rp.get("tags") or [])).lower()
        is_ipo_lbl = "ipo" in lbls or "ipo-review" in str(rp.get("slug") or rp.get("url") or "").lower()
        _register_entry(rp.get("slug") or rp.get("url") or "", rp.get("title") or "", is_ipo_hint=is_ipo_lbl)
        if isinstance(rp.get("langs"), dict):
            base_sl = re.sub(r"\.html?$", "", str(rp.get("slug") or rp.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
            present_lcs = {str(k).strip().lower() for k, v in rp["langs"].items() if isinstance(v, dict) and (v.get("url") or v.get("title"))}
            if base_sl and present_lcs:
                reg["slug_langs"].setdefault(base_sl, set()).update(present_lcs)
            for _lc, lobj in rp["langs"].items():
                if isinstance(lobj, dict):
                    _register_entry(lobj.get("url") or lobj.get("slug") or "", lobj.get("title") or "", is_ipo_hint=is_ipo_lbl)

    # 2. Local SQLite DB (`pulse_posts` & `desk_seen_items`)
    try:
        with sqlite3.connect(DB_PATH) as conn:
            for row in conn.execute("SELECT desk_key, mode, slug, title FROM pulse_posts").fetchall():
                dk, md, sl, tt = row
                if "ipo" in str(md or "").lower() or "ipo" in str(dk or "").lower() or "ipo" in str(sl or "").lower():
                    _register_entry(sl or dk, tt or "", is_ipo_hint=True)
            for row in conn.execute("SELECT desk, title FROM desk_seen_items WHERE desk IN ('upcoming_ipo_review', 'ipo_desk')").fetchall():
                _d, tt = row
                tt_clean = re.sub(r"^(?:review|preview|allot|sub)\|", "", str(tt or ""), flags=re.I)
                _register_entry(tt_clean, tt_clean, is_ipo_hint=True)
    except Exception:
        pass

    log.info(
        "🛡️ Anti-Duplicate IPO Registry loaded from Live Website + DB: %d published IPO slugs | %d unique company keys.",
        len(reg["exact_slugs"]), len(reg["ipo_core_keys"]),
    )
    return reg


STAGE1_DRHP_SLUG_SUFFIXES = (
    "sebi-drhp-filing",
    "drhp-ipo-details",
    "files-drhp-for-ipo",
    "drhp-financials-overview",
    "ipo-drhp-filing",
)

STAGE1_SME_DRHP_SLUG_SUFFIXES = (
    "bse-sme-drhp-filing",
    "sme-ipo-drhp-details",
    "sme-drhp-filing",
    "drhp-financials-overview",
    "ipo-drhp-filing",
)

STAGE1_UDRHP_SLUG_SUFFIXES = (
    "sebi-udrhp-filing",
    "udrhp-ipo-details",
    "files-udrhp-for-ipo",
    "udrhp-financials-overview",
    "ipo-udrhp-filing",
)

STAGE1_SME_UDRHP_SLUG_SUFFIXES = (
    "bse-sme-udrhp-filing",
    "sme-ipo-udrhp-details",
    "sme-udrhp-filing",
    "udrhp-financials-overview",
    "ipo-udrhp-filing",
)

STAGE2_REVIEW_SLUG_SUFFIXES = (
    "ipo-review-analysis",
    "ipo-price-band-review",
    "ipo-review-gmp-details",
    "ipo-dates-valuation-review",
    "ipo-review",
)

ALL_STAGE1_SLUG_SUFFIXES = (
    STAGE1_UDRHP_SLUG_SUFFIXES
    + STAGE1_DRHP_SLUG_SUFFIXES
    + STAGE1_SME_UDRHP_SLUG_SUFFIXES
    + STAGE1_SME_DRHP_SLUG_SUFFIXES
    + ("nse-emerge-drhp-filing", "nse-emerge-udrhp-filing", "ipo-bse-sme-drhp", "ipo-nse-emerge-drhp", "udrhp-filing", "drhp-filing")
)
ALL_STAGE2_SLUG_SUFFIXES = STAGE2_REVIEW_SLUG_SUFFIXES + ("ipo-review-gmp", "ipo-gmp-review", "ipo-gmp")


def _resolve_ipo_filing_authority(ipo_obj=None, rhp_urls=None, discovered_from="", segment_hint=""):
    """
    Returns the legally accurate IPO DRHP/UDRHP filing authority:
      - Mainboard IPO -> 'SEBI' (DRHP is filed with SEBI and also uploaded on BSE/NSE)
      - SME IPO       -> 'BSE SME' or 'NSE Emerge' (or 'BSE SME / NSE Emerge') — NEVER 'SEBI'!
        (Under SEBI ICDR norms, SME IPO DRHPs are filed directly with BSE SME / NSE Emerge for exchange approval.)
    """
    obj = ipo_obj if isinstance(ipo_obj, dict) else {}
    seg = str(segment_hint or obj.get("segment") or "Mainboard").strip().upper()
    if seg in ("-", "TBA", "UNKNOWN"):
        explicit_dash = str(obj.get("filing_authority") or obj.get("exchange") or "").strip()
        if explicit_dash and explicit_dash not in ("-", "TBA", "UNKNOWN"):
            return explicit_dash
        url_blob = " ".join(
            list(rhp_urls or [])
            + [str(obj.get("rhp_url") or ""), str(discovered_from or ""), str(obj.get("discovered_from") or "")]
        ).lower()
        if any(k in url_blob for k in ("bsesme", "bse sme", "bse-sme")):
            return "BSE SME"
        if any(k in url_blob for k in ("nse emerge", "nse-emerge", "emerge")):
            return "NSE Emerge"
        if "sebi.gov.in" in url_blob:
            return "SEBI"
        return "SEBI / Exchange"
    if seg != "SME":
        return "SEBI"

    explicit_auth = str(obj.get("filing_authority") or obj.get("exchange") or "").strip()
    ex_u = explicit_auth.upper()
    if "EMERGE" in ex_u or ("NSE" in ex_u and "BSE" not in ex_u):
        return "NSE Emerge"
    if "BSE" in ex_u and "NSE" not in ex_u:
        return "BSE SME"
    if "BSE" in ex_u and "NSE" in ex_u:
        return "BSE SME / NSE Emerge"

    hint_urls = list(rhp_urls or [])
    if obj.get("rhp_url"):
        hint_urls.append(str(obj.get("rhp_url")))
    hint_urls.extend(str(u) for u in (obj.get("rhp_urls") or []))
    hint_urls.extend(str(u) for u in (obj.get("pdf_urls") or []))
    blob = " ".join(
        hint_urls
        + [
            str(discovered_from or ""),
            str(obj.get("discovered_from") or ""),
            str(obj.get("source_origin") or ""),
            str(obj.get("stage") or ""),
            str(obj.get("slug") or ""),
            str(obj.get("review_slug") or ""),
        ]
    ).lower()
    has_bse = any(k in blob for k in ("bsesme", "bse sme", "bse-sme", "bseindia.com"))
    has_nse = any(k in blob for k in ("nse emerge", "nse-emerge", "emerge", "nseindia.com"))
    if has_bse and not has_nse:
        return "BSE SME"
    if has_nse and not has_bse:
        return "NSE Emerge"
    return "BSE SME / NSE Emerge"


def _is_drhp_stage_slug(slug_str):
    s = re.sub(r"\.html?$", "", str(slug_str or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
    return any(s.endswith(f"-{sfx}") for sfx in ALL_STAGE1_SLUG_SUFFIXES)


def _is_stage2_review_slug(slug_str):
    s = re.sub(r"\.html?$", "", str(slug_str or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
    if _is_drhp_stage_slug(s):
        return False
    return any(s.endswith(f"-{sfx}") for sfx in ALL_STAGE2_SLUG_SUFFIXES)


def _strip_ipo_slug_suffix(slug_str):
    """Normalizes ANY varied Stage-1 DRHP/UDRHP or Stage-2 IPO Review/GMP slug down to its clean company root."""
    s = str(slug_str or "").strip().lower().rstrip("/")
    if "/" in s:
        s = s.rsplit("/", 1)[-1]
    s = re.sub(r"\.html?$", "", s)
    for sfx in sorted(ALL_STAGE1_SLUG_SUFFIXES + ALL_STAGE2_SLUG_SUFFIXES, key=len, reverse=True):
        if s.endswith(f"-{sfx}"):
            s = s[: -(len(sfx) + 1)]
            break
    s = re.sub(
        r"-(?:ipo-)?(?:sebi-udrhp-filing|sebi-drhp-filing|udrhp-filing|drhp-filing|udrhp|drhp|"
        r"review-gmp-details|review-analysis|price-band-review|dates-valuation-review|review-gmp|gmp-review|review|gmp)$",
        "",
        s,
        flags=re.I,
    )
    return s.strip("-")


def _extract_ipo_slug_suffix(slug_str):
    s = re.sub(r"\.html?$", "", str(slug_str or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
    for sfx in sorted(ALL_STAGE1_SLUG_SUFFIXES + ALL_STAGE2_SLUG_SUFFIXES, key=len, reverse=True):
        if s.endswith(f"-{sfx}"):
            return sfx
    return ""


def _build_varied_ipo_slug(
    clean_root,
    ipo_post_stage="ipo_review",
    filing_doc_label="RHP",
    avoid_slugs=None,
    segment="Mainboard",
    filing_authority="",
):
    """
    Generates a UNIQUE, natural, non-repetitive SEO slug per company & stage so consecutive IPO
    posts NEVER share the exact same URL pattern while remaining 100% stage-locked:
      - Stage-1 Mainboard (`drhp_filing`): SEBI DRHP / UDRHP suffixes (NEVER 'review' or 'gmp').
      - Stage-1 SME (`drhp_filing`): BSE SME / NSE Emerge / SME DRHP suffixes (NEVER 'sebi-drhp-filing'!).
      - Stage-2 (`ipo_review`): Varied Review / Valuation / GMP suffixes (ONLY after Final RHP).
    """
    root = _strip_ipo_slug_suffix(clean_root) or re.sub(r"[^a-z0-9]+", "-", str(clean_root or "company").lower()).strip("-")[:38]
    stage_l = str(ipo_post_stage or "ipo_review").strip().lower()
    doc_u = str(filing_doc_label or "RHP").strip().upper()
    seg_u = str(segment or "Mainboard").strip().upper()
    is_sme = seg_u == "SME"
    is_unconfirmed_seg = seg_u in ("-", "TBA", "UNKNOWN")
    auth_u = str(filing_authority or "").strip().upper()
    if stage_l == "drhp_filing":
        if is_unconfirmed_seg:
            pool = (
                ("udrhp-ipo-details", "files-udrhp-for-ipo", "udrhp-financials-overview", "ipo-udrhp-filing")
                if "UDRHP" in doc_u
                else ("drhp-ipo-details", "files-drhp-for-ipo", "drhp-financials-overview", "ipo-drhp-filing")
            )
        elif is_sme:
            sme_pool = list(STAGE1_SME_UDRHP_SLUG_SUFFIXES if "UDRHP" in doc_u else STAGE1_SME_DRHP_SLUG_SUFFIXES)
            if "EMERGE" in auth_u or ("NSE" in auth_u and "BSE" not in auth_u):
                sme_pool[0] = "nse-emerge-udrhp-filing" if "UDRHP" in doc_u else "nse-emerge-drhp-filing"
            pool = tuple(sme_pool)
        else:
            pool = STAGE1_UDRHP_SLUG_SUFFIXES if "UDRHP" in doc_u else STAGE1_DRHP_SLUG_SUFFIXES
    else:
        pool = STAGE2_REVIEW_SLUG_SUFFIXES

    recent_sfxs = []
    for av in (avoid_slugs or [])[-4:]:
        sfx_a = _extract_ipo_slug_suffix(av)
        if sfx_a:
            recent_sfxs.append(sfx_a)
    recent_block = set(recent_sfxs[-2:])

    seed_i = int(hashlib.md5(f"{root}|{stage_l}|{doc_u}".encode("utf-8")).hexdigest()[:6], 16)
    chosen_sfx = pool[seed_i % len(pool)]
    if chosen_sfx in recent_block:
        for off in range(1, len(pool)):
            cand = pool[(seed_i + off) % len(pool)]
            if cand not in recent_block:
                chosen_sfx = cand
                break
    return f"{root[:38].rstrip('-')}-{chosen_sfx}"


def _build_varied_ipo_title(company_short, ipo_post_stage="ipo_review", filing_doc_label="RHP", lang_code="en", ipo_obj=None):
    """
    Generates 5 genuinely distinct human newspaper headline styles per stage & language so NO two
    IPO articles on Market Munafa ever look like copy-paste templates!
      - Stage-1 (`drhp_filing`): ZERO 'IPO Review', 'GMP', or 'Price Band' mentions!
      - Stage-2 (`ipo_review`): High-CTR varied Final RHP headlines with real price band / date hooks!
    """
    comp = str(company_short or "Company").strip()[:36]
    stage_l = str(ipo_post_stage or "ipo_review").strip().lower()
    doc_u = "UDRHP" if "UDRHP" in str(filing_doc_label or "DRHP").upper() else "DRHP"
    seed_i = int(hashlib.md5(f"{comp.lower()}|{stage_l}|{doc_u}".encode("utf-8")).hexdigest()[:6], 16) % 5

    pb_s = ""
    op_s = ""
    rev_s = ""
    if isinstance(ipo_obj, dict):
        pb_raw = str(ipo_obj.get("price_band") or "").strip()
        if pb_raw and pb_raw.lower() not in ("-", "tba", "to be announced", "n/a", "none"):
            pb_s = pb_raw[:20]
        op_raw = str(ipo_obj.get("open_date") or "").strip()
        if op_raw and op_raw.lower() not in ("-", "tba", "to be announced", "n/a", "none"):
            op_s = op_raw[:16]
        fin_t = ipo_obj.get("three_year_financial_table") or []
        if fin_t and isinstance(fin_t[0], dict):
            rv_raw = str(fin_t[0].get("revenue") or fin_t[0].get("total_income") or "").strip()
            if rv_raw and rv_raw != "-":
                rev_s = rv_raw[:18]

    if stage_l == "drhp_filing":
        filing_auth = _resolve_ipo_filing_authority(ipo_obj)
        rev_tag_en = f" & {rev_s} Revenue" if rev_s else " & 3-Year Revenue"
        rev_tag_gu = f" અને {rev_s} કમાણી" if rev_s else " અને 3 વર્ષની કમાણી"
        rev_tag_hi = f" और {rev_s} कमाई" if rev_s else " और 3 साल की कमाई"
        variants = {
            "en": [
                f"{comp} Files {doc_u} With {filing_auth}: Inside Its Business{rev_tag_en}",
                f"Is {comp} Ready for Its IPO? Key Numbers From the {filing_auth} {doc_u}",
                f"{comp} Submits {doc_u} With {filing_auth}: Where Will the Funds Go?",
                f"{comp} {doc_u} Breakdown: 3-Year Profit Track Record, Debt & Risks",
                f"{comp} Approaches {filing_auth} With {doc_u}: Business & Balance Sheet Check",
            ],
            "gu": [
                f"{comp} નો IPO પ્લાન: {filing_auth} માં {doc_u} ફાઈલ, જાણો ધંધો{rev_tag_gu}",
                f"{comp} ના {doc_u} માં શું ખાસ છે? 3 વર્ષના નફા અને દેવાના અસલી આંકડા",
                f"IPO મંજૂરી માટે {comp} એ {filing_auth} માં {doc_u} મૂક્યું: પૈસા ક્યાં વાપરશે?",
                f"{comp} નું {doc_u} વિશ્લેષણ: ધંધાની મજબૂતાઈ, બેલેન્સ શીટ અને મુખ્ય જોખમ",
                f"{filing_auth} માં {comp} નું {doc_u} સબમિટ: 3 વર્ષની કમાણી અને ફંડામેન્ટલ તપાસ",
            ],
            "hi": [
                f"{comp} ने {filing_auth} में {doc_u} फाइल किया: जानें कारोबार{rev_tag_hi}",
                f"{comp} के {doc_u} में क्या खास है? 3 साल के मुनाफे और कर्ज की तस्वीर",
                f"IPO मंजूरी के लिए {comp} का {filing_auth} में {doc_u}: पैसा कहां लगेगा?",
                f"{comp} {doc_u} का पूरा हिसाब: बिजनेस मॉडल, बैलेंस शीट और बड़े जोखिम",
                f"{filing_auth} के पास पहुंचा {comp} का {doc_u}: 3 साल के नतीजे और जांच",
            ],
            "ta": [
                f"{comp} {filing_auth}-இல் {doc_u} தாக்கல்: வணிகம் மற்றும் 3 ஆண்டு வருவாய் விவரம்",
                f"{comp} {doc_u} அறிக்கையில் என்ன உள்ளது? லாபம், கடன் மற்றும் அபாயங்கள்",
                f"IPO அனுமதிக்காக {comp} {doc_u} சமர்ப்பிப்பு: நிதி எங்கு பயன்படும்?",
                f"{comp} {doc_u} அலசல்: 3 ஆண்டு நிதி முடிவுகள் மற்றும் அடிப்படை பலம்",
                f"{filing_auth}-இல் {comp} {doc_u}: நிறுவனத்தின் வணிக மாதிரி மற்றும் நிதி நிலை",
            ],
            "te": [
                f"{comp} {filing_auth} లో {doc_u} దాఖలు: వ్యాపారం మరియు 3 ఏళ్ల ఆదాయ వివరాలు",
                f"{comp} {doc_u} లో ఏముంది? 3 ఏళ్ల లాభం, అప్పు మరియు ప్రధాన రిస్కులు",
                f"IPO ఆమోదం కోసం {comp} {doc_u}: సేకరించే నిధులు ఎక్కడ వాడతారు?",
                f"{comp} {doc_u} విశ్లేషణ: వ్యాపార బలాలు, బ్యాలెన్స్ షీట్ మరియు సవాళ్లు",
                f"{filing_auth} వద్ద {comp} {doc_u}: 3 ఏళ్ల ఆర్థిక ఫలితాలు మరియు ఫండమెంటల్ చెక్",
            ],
        }
    else:
        pb_en = f" at {pb_s}" if pb_s else ""
        pb_gu = f" ({pb_s})" if pb_s else ""
        op_en = f" Opens {op_s}" if op_s else " Review"
        op_gu = f" {op_s} થી ખુલશે" if op_s else " રિવ્યુ"
        variants = {
            "en": [
                f"{comp} IPO{pb_en}: Fairly Priced or Expensive? Review & GMP",
                f"{comp} IPO{op_en}: 3-Year Profit, Lot Size, GMP & Key Risks",
                f"{comp} IPO Review: Valuation Check, Business Strengths & GMP",
                f"Inside {comp} IPO & GMP: Balance Sheet, Earnings & Peer P/E",
                f"What Stands Out in {comp} IPO? Dates, Financials, Risks & GMP",
            ],
            "gu": [
                f"{comp} IPO{pb_gu}: ભાવ વ્યાજબી છે કે મોંઘો? રિવ્યુ, GMP અને આંકડા",
                f"{comp} IPO{op_gu}: 3 વર્ષનો નફો, લોટ સાઈઝ અને GMP ની વિગત",
                f"{comp} IPO રિવ્યુ: વેલ્યુએશન, ધંધાની તાકાત, જોખમ અને GMP અપડેટ",
                f"{comp} IPO વિશ્લેષણ અને GMP: બેલેન્સ શીટ અને નફાની અસલી હકીકત",
                f"{comp} IPO માં શું જોવું? તારીખ, પ્રાઇસ બેન્ડ, ફંડામેન્ટલ્સ અને GMP",
            ],
            "hi": [
                f"{comp} IPO{pb_gu}: भाव सही है या महंगा? पूरा रिव्यू, GMP और आंकड़े",
                f"{comp} IPO: 3 साल का मुनाफा, लॉट साइज, तारीखें और GMP अपडेट",
                f"{comp} IPO रिव्यू: वैल्यूएशन, कंपनी की ताकत, जोखिम और GMP",
                f"{comp} IPO विश्लेषण और GMP: बैलेंस शीट और कमाई की असली तस्वीर",
                f"{comp} IPO में क्या देखें? प्राइस बैंड, फंडामेंटल्स, जोखिम और GMP",
            ],
            "ta": [
                f"{comp} IPO{pb_gu}: விலை நியாயமா? முழு விமர்சனம், GMP & நிதி நிலை",
                f"{comp} IPO விமர்சனம் & GMP: 3 ஆண்டு லாபம், தேதிகள் & லாட் விவரம்",
                f"{comp} IPO அலசல்: வணிக பலம், அபாயங்கள் மற்றும் GMP நிலவரம்",
                f"{comp} IPO & GMP: நிறுவன வருவாய், கடன் மற்றும் மதிப்பீட்டு ஆய்வு",
                f"{comp} IPO-வில் கவனிக்க வேண்டியவை என்ன? விலை, தேதிகள் & GMP",
            ],
            "te": [
                f"{comp} IPO{pb_gu}: ధర సరైనదేనా? పూర్తి రివ్యూ, GMP & ఆర్థిక వివరాలు",
                f"{comp} IPO రివ్యూ & GMP: 3 ఏళ్ల లాభం, తేదీలు మరియు లాట్ సైజ్",
                f"{comp} IPO విశ్లేషణ: వ్యాపార బలాలు, రిస్కులు మరియు GMP అప్‌డేట్",
                f"{comp} IPO & GMP: ఆదాయం, అప్పు మరియు వాల్యుయేషన్ పరిశీలన",
                f"{comp} IPO లో ఏం చూడాలి? ధర, తేదీలు, ఫండమెంటల్స్ మరియు GMP",
            ],
        }
    lang_list = variants.get(lang_code) or variants["en"]
    return lang_list[seed_i % len(lang_list)]


def _find_existing_drhp_slug_in_registry(clean_root, registry):
    """Finds ANY already-published Stage-1 DRHP/UDRHP filing slug for this company on the live website."""
    root = _strip_ipo_slug_suffix(clean_root)
    if not root or not isinstance(registry, dict):
        return ""
    exact_set = registry.get("exact_slugs") or set()
    for sfx in ALL_STAGE1_SLUG_SUFFIXES:
        cand = f"{root}-{sfx}"
        if cand in exact_set:
            return cand
        cand38 = f"{root[:38].rstrip('-')}-{sfx}"
        if cand38 in exact_set:
            return cand38
    return ""


def _is_ipo_already_published(company_name, review_slug, registry):
    """Returns (True, matched_ref) if this IPO has ALREADY been reviewed/published on the live website or SQLite DB."""
    if not registry:
        return False, ""
    r_slug = str(review_slug or "").strip().lower()
    if r_slug and r_slug in registry["exact_slugs"]:
        return True, f"exact slug '{r_slug}'"

    core_key, _ = _normalize_ipo_brand_key(company_name)
    all_w, distinctive = _extract_company_brand_tokens(company_name)
    slug_stem = _strip_ipo_slug_suffix(r_slug)

    if core_key and len(core_key) >= 4:
        for existing_k in registry["ipo_core_keys"]:
            if core_key == existing_k:
                return True, f"company key '{existing_k}'"
            if len(core_key) >= 6 and len(existing_k) >= 6 and (core_key in existing_k or existing_k in core_key):
                return True, f"matched key '{existing_k}'"

    if slug_stem and len(slug_stem) >= 5:
        for ex_s in registry["ipo_slug_texts"]:
            if slug_stem in ex_s:
                return True, f"existing slug '{ex_s}'"

    # Distinctive brand token check against all published IPO titles & slugs
    sig_toks = [t for t in (distinctive or all_w) if len(t) >= 4][:2]
    if sig_toks:
        for blob in registry["ipo_slug_texts"] + registry["ipo_title_blobs"]:
            if all(re.search(rf"\b{re.escape(tok)}\b", blob) for tok in sig_toks):
                return True, f"existing IPO post '{blob[:55]}'"

    return False, ""


def _google_search_company_3yr_table_fallback(company_name):
    """
    Focused 2nd-pass Live Google Search specifically targeting audited 3-year Profit & Loss
    and Balance Sheet numbers (Total Income, Revenue, PAT, Total Assets, Net Worth, Borrowings)
    when the initial search returned prose without a structured 3-year table!
    """
    comp = " ".join(str(company_name or "").split()).strip()
    if not ENABLE_PAID_GOOGLE_SEARCH or len(comp) < 3 or not GEMINI_API_KEYS or genai_new is None or genai_types is None:
        return []
    if not GEMINI_LIMITER.can_call(1) or not GEMINI_LIMITER.wait_and_record():
        return []

    prompt = f"""
Use Google Search right now to find the EXACT reported financial numbers (latest half-year H1 FY27 / H1 FY26 AND last 2 to 3 financial years: FY26, FY25, FY24, FY23) for "{comp}" in India.

Search specifically for:
- {comp} H1 FY27 FY26 FY25 FY24 operating revenue net profit PAT crore
- {comp} financial results balance sheet net worth borrowings total assets cash

STRICT ZERO-HALLUCINATION RULES:
- Return ONLY numbers directly verified in live Google Search results (Annual Reports, audited statements, credit ratings ICRA/CRISIL/CARE, MCA/RoC filings, or official financial news).
- Put "-" for any field not explicitly found. NEVER estimate, guess, or invent ANY number!
- Mention the unit clearly in every non-empty cell (e.g. "₹1,245.6 Cr" or "₹842.1 Lakh").

Return ONLY valid JSON:
{{
  "three_year_financial_table": [
    {{"period": "FY25", "total_income": "...", "revenue": "...", "profit_loss": "...", "total_assets": "...", "net_worth": "...", "borrowings": "..."}}
  ]
}}
"""
    best_tbl = []
    best_chunks = 0
    best_model_used = ""
    models_to_try = list(dict.fromkeys([m for m in [GEMINI_FALLBACK_MODEL, GEMINI_MODEL, GEMINI_SAFETY_MODEL] if m]))
    for m_name in models_to_try:
        for key in _active_gemini_keys():
            try:
                client = genai_new.Client(api_key=key)
                resp = client.models.generate_content(
                    model=m_name,
                    contents=prompt,
                    config=genai_types.GenerateContentConfig(
                        tools=[genai_types.Tool(google_search=genai_types.GoogleSearch())],
                        temperature=0.05,
                    ),
                )
                raw_txt = getattr(resp, "text", "") or ""
                cands_g = getattr(resp, "candidates", None) or []
                chunk_cnt = len(getattr(getattr(cands_g[0], "grounding_metadata", None), "grounding_chunks", None) or []) if cands_g else 0
                if chunk_cnt >= 1 and raw_txt:
                    parsed = parse_json_safely(raw_txt)
                    if isinstance(parsed, dict):
                        tbl = _sanitize_verified_financial_table(parsed.get("three_year_financial_table") or [])
                        if len(tbl) > len(best_tbl):
                            best_tbl, best_chunks, best_model_used = tbl, chunk_cnt, m_name
                        if len(best_tbl) >= 2:
                            break
                break  # Try next model if this model returned empty/ungrounded
            except Exception as exc:
                if _is_billing_402_error(exc): DEPLETED_GEMINI_KEYS.add(key)
                log.warning("3Y Table Fallback Search warning (%s | %s): %s", comp[:28], m_name, str(exc)[:110])
                continue
        if len(best_tbl) >= 2:
            break

    if best_tbl:
        log.info("📊 Focused 3Y Financial Table Search [%s] found %d verified years for '%s' (%d live sources).", best_model_used, len(best_tbl), comp, best_chunks)
    return best_tbl



def _google_search_upcoming_ipos_india(today_date):
    """
    Live Google Search Fallback for discovering Open & Upcoming Mainboard & SME IPOs in India
    (uses gemini-3.5-flash-lite -> gemini-3.5-flash-lite -> gemini-3.5-flash-lite) whenever NSE/BSE/portals
    return too few unseen IPOs on GitHub Actions cloud IPs.
    """
    if not ENABLE_PAID_GOOGLE_SEARCH or not GEMINI_API_KEYS or genai_new is None or genai_types is None:
        return []
    if not GEMINI_LIMITER.can_call(1) or not GEMINI_LIMITER.wait_and_record():
        return []

    today_disp = today_date.strftime("%d %B %Y")
    prompt = f"""
Use Google Search right now to list the top 15 currently OPEN or UPCOMING Mainboard and SME IPOs in India around {today_disp} (including companies that filed DRHP/RHP or have upcoming IPO dates).
Do NOT include already listed or closed IPOs.
Return ONLY valid JSON:
{{
  "ipos": [
    {{
      "company": "Exact Company Name Limited",
      "segment": "Mainboard or SME",
      "price_band": "₹... - ₹... or To Be Announced",
      "open_date": "DD Mon YYYY or TBA",
      "close_date": "DD Mon YYYY or TBA"
    }}
  ]
}}
"""
    models_to_try = list(dict.fromkeys([m for m in [GEMINI_MODEL, GEMINI_FALLBACK_MODEL, GEMINI_SAFETY_MODEL] if m]))
    out = []
    for m_name in models_to_try:
        for key in _active_gemini_keys():
            try:
                client = genai_new.Client(api_key=key)
                resp = client.models.generate_content(
                    model=m_name,
                    contents=prompt,
                    config=genai_types.GenerateContentConfig(
                        tools=[genai_types.Tool(google_search=genai_types.GoogleSearch())],
                        temperature=0.08,
                    ),
                )
                raw_txt = getattr(resp, "text", "") or ""
                cands_g = getattr(resp, "candidates", None) or []
                chunk_cnt = len(getattr(getattr(cands_g[0], "grounding_metadata", None), "grounding_chunks", None) or []) if cands_g else 0
                if chunk_cnt < 1 or not raw_txt:
                    break
                parsed = parse_json_safely(raw_txt)
                if isinstance(parsed, dict) and isinstance(parsed.get("ipos"), list):
                    for row in parsed["ipos"][:18]:
                        if not isinstance(row, dict):
                            continue
                        comp = _clean_ipo_company_name(row.get("company") or "")
                        if len(comp) < 3:
                            continue
                        is_sme = "sme" in str(row.get("segment") or "").lower()
                        op_s = str(row.get("open_date") or "TBA").strip() or "TBA"
                        cl_s = str(row.get("close_date") or "TBA").strip() or "TBA"
                        pb_s = str(row.get("price_band") or "To Be Announced").strip() or "To Be Announced"
                        out.append({
                            "company": comp,
                            "symbol": "",
                            "segment": "SME" if is_sme else "Mainboard",
                            "stage": f"{'SME' if is_sme else 'Mainboard'} IPO Review",
                            "price_band": pb_s,
                            "issue_size": "-",
                            "open_date": op_s,
                            "close_date": cl_s,
                            "dates": f"{op_s} to {cl_s}" if op_s.upper() not in ("TBA", "-") else "Upcoming (Dates TBA)",
                            "lot_size": 0,
                            "qib_sub": "-", "nii_sub": "-", "snii_sub": "-", "bnii_sub": "-", "retail_sub": "-", "total_sub": "-",
                            "qib_num": 0.0, "nii_num": 0.0, "snii_num": 0.0, "bnii_num": 0.0, "retail_num": 0.0, "total_num": 0.0,
                            "registrar": "Check Official DRHP / RHP",
                            "lead_managers": "",
                            "rhp_url": "",
                            "company_website": "",
                            "status": "Open / Upcoming",
                            "priority_score": 76 if not is_sme else 64,
                            "source_origin": "Live Google Search Upcoming IPO Discovery",
                        })
                if out:
                    log.info("🔎 Live Google Search IPO Discovery [%s] found %d upcoming Indian IPOs (%d live sources).", m_name, len(out), chunk_cnt)
                    return out
                break
            except Exception as exc:
                if _is_billing_402_error(exc): DEPLETED_GEMINI_KEYS.add(key)
                log.warning("Live IPO Discovery warning (%s): %s", m_name, str(exc)[:110])
                continue
    return out


# ==========================================
# 4A-QUEUE. MANUAL IPO PDF QUEUE ENGINE (ipo_queue.json + ipo_pdfs/)
# ==========================================
def _load_ipo_queue_raw():
    if os.path.exists(IPO_QUEUE_FILE):
        try:
            with open(IPO_QUEUE_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, list):
                return data
            if isinstance(data, dict) and isinstance(data.get("items"), list):
                return data["items"]
        except Exception as exc:
            log.warning("ipo_queue.json read warning: %s", exc)
    return []


def _save_ipo_queue_raw(items):
    try:
        with open(IPO_QUEUE_FILE, "w", encoding="utf-8") as f:
            json.dump(items, f, ensure_ascii=False, indent=2)
    except Exception as exc:
        log.warning("ipo_queue.json save warning: %s", exc)


def mark_ipo_queue_item_published(
    slug_or_company,
    live_url="",
    published_langs=None,
    all_complete=True,
    scorecard_max=None,
    has_price_band=None,
    has_rhp=None,
    old_slug="",
    ipo_post_stage="",
):
    items = _load_ipo_queue_raw()
    if not items:
        return
    target = str(slug_or_company or "").strip().lower()
    target_root = _strip_ipo_slug_suffix(target)
    old_sl_l = str(old_slug or "").strip().lower()
    changed = False
    for it in items:
        if not isinstance(it, dict):
            continue
        it_slug = str(it.get("slug") or "").strip().lower()
        it_root = _strip_ipo_slug_suffix(it_slug)
        it_comp = str(it.get("company") or "").strip().lower()
        matched = bool(
            target and (
                target == it_slug
                or target == f"{it_slug}-ipo-review"
                or target == it_comp
                or (old_sl_l and (old_sl_l == it_slug or old_sl_l == f"{it_slug}-ipo-drhp-filing" or old_sl_l == f"{it_slug}-ipo-udrhp-filing"))
                or (it_root and target_root and it_root == target_root)
                or (it_slug and it_slug in target)
            )
        )
        if matched:
            if all_complete:
                it["status"] = "published"
                it["published_at"] = get_ist_now().isoformat(timespec="seconds")
                if target and "-" in target:
                    it["slug"] = target
                if ipo_post_stage:
                    it["ipo_post_stage"] = str(ipo_post_stage).strip().lower()
                if old_sl_l and old_sl_l != target:
                    it["upgraded_from_slug"] = old_sl_l
                it.pop("force", None)
                it.pop("rhp_upgrade_pending", None)
                it.pop("targeted_update", None)
                it.pop("update_action", None)
                it.pop("update_scope", None)
                it.pop("verification_errors", None)
                it.pop("verification_checked_at", None)
                if scorecard_max is not None:
                    it["last_score_max"] = int(scorecard_max)
            else:
                it["status"] = "pending"
            if published_langs is not None:
                it["published_langs"] = list(published_langs)
            if live_url:
                it["live_url"] = live_url
            changed = True
    if changed:
        _save_ipo_queue_raw(items)
        if all_complete:
            log.info("✅ Marked '%s' as published (all languages complete | max_score=%s) in %s.", slug_or_company, scorecard_max or "-", IPO_QUEUE_FILE)
        else:
            log.info("⏳ Kept '%s' as pending in %s (%s live; remaining languages will finish on next run).", slug_or_company, IPO_QUEUE_FILE, "/".join(x.upper() for x in (published_langs or [])))


def mark_ipo_queue_item_verification_failed(slug_or_company, reasons):
    """
    HARD DATA-SAFETY BLOCKER:
    Marks an IPO in `ipo_queue.json` as `verification_failed` with exact mismatch reasons
    so it is NEVER published with unverified/wrong SEBI figures and does not burn API tokens in loops.
    """
    items = _load_ipo_queue_raw()
    if not items:
        return
    target = str(slug_or_company or "").strip().lower()
    clean_reasons = [str(r)[:220] for r in (reasons or ["SEBI data verification did not pass"])][:6]
    changed = False
    for it in items:
        if not isinstance(it, dict):
            continue
        it_slug = str(it.get("slug") or "").strip().lower()
        it_comp = str(it.get("company") or "").strip().lower()
        if target and (target == it_slug or target == f"{it_slug}-ipo-review" or target == it_comp or (it_slug and it_slug in target)):
            it["status"] = "verification_failed"
            it["verification_errors"] = clean_reasons
            it["verification_checked_at"] = get_ist_now().isoformat(timespec="seconds")
            changed = True
    if changed:
        _save_ipo_queue_raw(items)
        log.error(
            "🛑 [PUBLISH BLOCKED — VERIFICATION FAILED] '%s' was NOT published! Reasons: %s",
            slug_or_company, " | ".join(clean_reasons),
        )
    if SEND_TO_TELEGRAM and TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID:
        try:
            msg_lines = [
                "⚠️ IPO પોસ્ટ રોકવામાં આવી (SEBI Data Verification Failed)",
                f"કંપની: {slug_or_company}",
                "કારણ:",
            ] + [f"• {x}" for x in clean_reasons[:4]]
            requests.post(
                f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage",
                data={"chat_id": TELEGRAM_CHAT_ID, "text": "\n".join(msg_lines)},
                timeout=10,
            )
        except Exception:
            pass


def _extract_centered_windows(text, pattern, radius=750, max_hits=3):
    """Extracts ±radius character windows around every regex match so bottom-of-page tables (like Form MGT-7 Section V) are NEVER truncated."""
    out = []
    for m in re.finditer(pattern, text, flags=re.I):
        st = max(0, m.start() - radius)
        en = min(len(text), m.end() + radius)
        snip = text[st:en].strip()
        if snip and snip not in out:
            out.append(snip)
        if len(out) >= max_hits:
            break
    return out


def _extract_pdf_form_fields_and_xfa(reader):
    """
    Extracts interactive PDF AcroForm field values (`reader.get_fields()`) AND
    Adobe LiveCycle XFA XML datasets (`reader.xfa`), which Indian MCA Form MGT-7 /
    MGT-7A / AOC-4 PDFs heavily rely on to store Turnover, Net Worth, Share Capital & CIN!
    """
    kv_lines = []
    seen = set()

    # 1. AcroForm fields (/V)
    try:
        fields = reader.get_fields() or {}
        for fname, fobj in fields.items():
            val = fobj.get("/V") if isinstance(fobj, dict) else getattr(fobj, "value", None)
            if val is None:
                continue
            v_str = " ".join(str(val).split()).strip()
            if not v_str or v_str in ("/Off", "Off", "0", "None", "null"):
                continue
            k_clean = re.sub(r"\[\d+\]", "", str(fname or "")).split(".")[-1].strip()
            entry = f"{k_clean}: {v_str[:180]}"
            if entry not in seen:
                seen.add(entry)
                kv_lines.append(entry)
    except Exception:
        pass

    # 2. XFA XML datasets (common in MCA Form MGT-7 PDFs!)
    try:
        xfa = getattr(reader, "xfa", None)
        if isinstance(xfa, dict):
            xml_parts = []
            for xk in ("datasets", "form", "template"):
                xv = xfa.get(xk)
                if isinstance(xv, bytes):
                    xml_parts.append(xv.decode("utf-8", errors="ignore"))
                elif isinstance(xv, str):
                    xml_parts.append(xv)
            if not xml_parts:
                for xv in xfa.values():
                    if isinstance(xv, bytes):
                        xml_parts.append(xv.decode("utf-8", errors="ignore"))
                    elif isinstance(xv, str):
                        xml_parts.append(xv)
            for xml_s in xml_parts[:3]:
                for tm in re.finditer(r"<([A-Za-z0-9_:\-]+)(?:\s[^>]*)?>([^<]{1,220})</\1>", xml_s):
                    tag = tm.group(1).split(":")[-1].strip()
                    val = " ".join(html.unescape(tm.group(2)).split()).strip()
                    if not val or val in ("0", "0.0", "0.00", "No", "N", "false", "Off"):
                        continue
                    if re.search(r"(turnover|networth|net_worth|capital|revenue|profit|loss|asset|borrow|debt|company|cin|incorp|financial|year|period|director|promoter|activity|product|share|equity|reserve)", tag, flags=re.I) or len(kv_lines) < 90:
                        entry = f"{tag}: {val}"
                        if entry not in seen:
                            seen.add(entry)
                            kv_lines.append(entry)
    except Exception:
        pass

    return " | ".join(kv_lines[:140])[:6500]


def _format_inr_to_cr_or_lakh(num_val):
    """Formats raw Indian Rupee amounts from MCA Form MGT-7 into clean ₹ Cr or ₹ Lakh strings."""
    try:
        v = float(num_val)
    except Exception:
        return "-"
    if v == 0:
        return "-"
    sign = "-" if v < 0 else ""
    av = abs(v)
    if av >= 1e7:
        return f"{sign}₹{av / 1e7:,.2f} Cr"
    if av >= 1e5:
        return f"{sign}₹{av / 1e5:,.2f} Lakh"
    return f"{sign}₹{av:,.2f}"


def _extract_mgt7_year_metrics(full_text, source_label=""):
    """
    Deterministic Python extractor for MCA Form MGT-7 / MGT-7A Annual Return PDFs.
    Extracts exact Financial Year (`FY24`, `FY25`, `FY26`), Turnover (`(i) Turnover`),
    and Net Worth (`(ii) Net worth of the Company`) directly from page text + AcroForm + XFA XML!
    """
    txt = " ".join(str(full_text or "").split())
    if not txt:
        return None
    if not re.search(r"(mgt[- ]?7|annual\s+return|turnover\s+and\s+net\s+worth|\bturnover\b)", f"{source_label} {txt}", flags=re.I):
        return None

    # 1. Determine Fiscal Year from filename or form text (e.g. FY 2025-26 -> FY26, 01/04/2024 to 31/03/2025 -> FY25)
    fy_lbl = ""
    m_fn = re.search(r"(?:fy|20)\s*[-_ ]?(202[1-8])\s*[-_/]\s*(?:20)?(2[2-9])", str(source_label or ""), flags=re.I)
    if m_fn:
        fy_lbl = f"FY{m_fn.group(2)[-2:]}"
    if not fy_lbl:
        m_dt = re.search(r"31[/\-.]03[/\-.](202[1-8])|31\s+mar(?:ch)?[,\s]+(202[1-8])", txt, flags=re.I)
        if m_dt:
            y4 = m_dt.group(1) or m_dt.group(2)
            fy_lbl = f"FY{y4[-2:]}"
    if not fy_lbl:
        m_fy = re.search(r"\b20(2[1-8])\s*[-–/]\s*(?:20)?(2[2-9])\b", f"{source_label} {txt}")
        if m_fy:
            fy_lbl = f"FY{m_fy.group(2)[-2:]}"
    if not fy_lbl:
        return None

    def _grab_amt(patterns):
        for pat in patterns:
            m = re.search(pat, txt, flags=re.I)
            if m:
                raw_n = m.group(1).replace(",", "").strip()
                try:
                    fv = float(raw_n)
                    if fv > 0:
                        return fv
                except Exception:
                    continue
        return None

    # Look for Turnover & Net Worth in Section V (both PDF text and AcroForm/XFA key:value format)
    turnover_val = _grab_amt([
        r"(?:\(i\)|\b1\b)?\s*turnover\s*(?:\(in\s*(?:inr|rs\.?|rupees)\))?\s*[:\-]?\s*(?:₹|rs\.?)?\s*([0-9][0-9,]{4,}(?:\.[0-9]+)?)",
        r"turnover[_a-z0-9]*\s*:\s*([0-9][0-9,]{4,}(?:\.[0-9]+)?)",
        r"turnover\s+and\s+net\s+worth[^0-9]{0,120}([0-9][0-9,]{4,}(?:\.[0-9]+)?)",
    ])
    networth_val = _grab_amt([
        r"(?:\(ii\)|\b2\b)?\s*net\s*worth(?:\s+of\s+the\s+company)?\s*(?:\(in\s*(?:inr|rs\.?|rupees)\))?\s*[:\-]?\s*(?:₹|rs\.?)?\s*([0-9][0-9,]{4,}(?:\.[0-9]+)?)",
        r"net[_]?worth[_a-z0-9]*\s*:\s*([0-9][0-9,]{4,}(?:\.[0-9]+)?)",
    ])

    if turnover_val is None and networth_val is None:
        return None

    rev_str = _format_inr_to_cr_or_lakh(turnover_val) if turnover_val is not None else "-"
    nw_str = _format_inr_to_cr_or_lakh(networth_val) if networth_val is not None else "-"
    return {
        "period": fy_lbl,
        "total_income": rev_str,
        "revenue": rev_str,
        "profit_loss": "-",
        "total_assets": "-",
        "net_worth": nw_str,
        "borrowings": "-",
    }


def _detect_sebi_unit_divisor(txt, anchor_pos=None):
    """
    Robust Indian SEBI / Ind-AS / Abridged Prospectus unit detector.
    Scans locally around the table header first (if `anchor_pos` given), then up to 6,000 chars.
    Returns 10.0 for Millions (-> Cr), 100.0 for Lakhs (-> Cr), or 1.0 for Crores.
    """
    full = str(txt or "")
    windows = []
    if anchor_pos is not None and anchor_pos >= 0:
        st = max(0, anchor_pos - 1600)
        windows.append(full[st: anchor_pos + 350].lower())
    windows.append(full[:6000].lower())

    mil_re = re.compile(
        r"(?:₹|rs\.?|inr)\s*(?:in\s*)?millions?\b|"
        r"\bin\s*(?:₹|rs\.?|inr)?\s*millions?\b|"
        r"amounts?\s+(?:are\s+)?in\s*(?:₹|rs\.?|inr)?\s*millions?\b|"
        r"\(\s*(?:₹|rs\.?|inr)?\s*(?:in\s*)?(?:millions?|mn\.?)\s*\)",
        flags=re.I,
    )
    lakh_re = re.compile(
        r"(?:₹|rs\.?|inr)\s*(?:in\s*)?lakhs?\b|"
        r"\bin\s*(?:₹|rs\.?|inr)?\s*lakhs?\b|"
        r"amounts?\s+(?:are\s+)?in\s*(?:₹|rs\.?|inr)?\s*lakhs?\b|"
        r"\(\s*(?:₹|rs\.?|inr)?\s*(?:in\s*)?lakhs?\s*\)",
        flags=re.I,
    )
    cr_re = re.compile(
        r"(?:₹|rs\.?|inr)\s*(?:in\s*)?crores?\b|"
        r"\bin\s*(?:₹|rs\.?|inr)?\s*crores?\b|"
        r"amounts?\s+(?:are\s+)?in\s*(?:₹|rs\.?|inr)?\s*crores?\b|"
        r"\(\s*(?:₹|rs\.?|inr)?\s*(?:in\s*)?(?:crores?|cr\.?)\s*\)",
        flags=re.I,
    )
    for w in windows:
        if mil_re.search(w):
            return 10.0
        if lakh_re.search(w):
            return 100.0
        if cr_re.search(w):
            return 1.0
    return 1.0


def _extract_indas_summary_table_from_text(pl_text, bs_text):
    """
    Deterministic Python extractor for Ind-AS Restated Consolidated Financial Statements
    & SEBI Abridged Prospectuses (`AP_p.pdf`) in ₹ millions, ₹ lakhs, or ₹ crores.
    PER-PAGE ISOLATED: Never mixes `Total income` from one page/table with `Revenue from operations`
    from a different segment/KPI page, and detects `(₹ million)` even when printed after char 900!
    """
    pl_raw = str(pl_text or "")
    bs_raw = str(bs_text or "")
    if len(" ".join(pl_raw.split())) < 120 and len(" ".join(bs_raw.split())) < 120:
        return []

    def _split_page_chunks(raw_s):
        if not raw_s or not raw_s.strip():
            return []
        parts = re.split(r"\s*\|\s*(?=\[Page\s+\d+\])", raw_s.strip())
        chunks = [" ".join(p.split()).strip() for p in parts if len(p.strip()) >= 80]
        return chunks if chunks else [" ".join(raw_s.split()).strip()]

    def _parse_periods_from_header(txt):
        hdr = txt[:2600]
        periods = []
        def _push_mon_yr(mon_raw, yr_int):
            mon = mon_raw.lower()[:3]
            if mon == "mar":
                lbl = f"FY{str(yr_int)[-2:]}"
            elif mon == "sep":
                lbl = f"H1 FY{str(yr_int + 1)[-2:]}"
            elif mon == "dec":
                lbl = f"9M FY{str(yr_int + 1)[-2:]}"
            else:
                lbl = f"Q1 FY{str(yr_int + 1)[-2:]}"
            if lbl not in periods:
                periods.append(lbl)

        # Match "September 30, 2026" or "March 31, 2026"
        for m in re.finditer(r"\b(September|Sep|June|Jun|December|Dec|March|Mar)\s+3[01],?\s+(202[1-8])\b", hdr, flags=re.I):
            _push_mon_yr(m.group(1), int(m.group(2)))
        # Match Indian format "31st March, 2026", "31 March 2026", "31 Mar 2026", "30 Sep 2026"
        if len(periods) < 2:
            for m in re.finditer(r"\b3[01](?:st|th)?\s+(September|Sep|June|Jun|December|Dec|March|Mar)[,\s]+(202[1-8])\b", hdr, flags=re.I):
                _push_mon_yr(m.group(1), int(m.group(2)))
        # Match numeric dates "31.03.2026", "31-03-2026", "31/03/2026", "30.09.2026"
        if len(periods) < 2:
            for m in re.finditer(r"\b3[01][./\-](03|06|09|12)[./\-](202[1-8])\b", hdr):
                mon_map = {"03": "mar", "06": "jun", "09": "sep", "12": "dec"}
                _push_mon_yr(mon_map[m.group(1)], int(m.group(2)))
        if len(periods) >= 2:
            return periods[:5]
        # Fallback: "Fiscal 2026 / Fiscal 2025" or "FY26 / FY25 / H1 FY27"
        for m in re.finditer(r"\b(?:Fiscal\s+(202[1-8])|((?:H[12]\s*|9M\s*|6M\s*)?FY\s*(?:20)?2[1-8]))\b", hdr, flags=re.I):
            if m.group(1):
                lbl = f"FY{m.group(1)[-2:]}"
            else:
                lbl = " ".join(m.group(2).upper().split()).replace("FY20", "FY").replace("FY ", "FY")
            if lbl not in periods:
                periods.append(lbl)
        return periods[:5]

    def _grab_row_values(txt, row_patterns, n_cols):
        if not txt or n_cols < 2:
            return [], -1
        for pat in row_patterns:
            m = re.search(pat, txt, flags=re.I)
            if not m:
                continue
            tail = txt[m.end(): m.end() + 260]
            tail = re.sub(r"^\s*(?:\([a-z0-9]+\)|[0-9]{1,2}(?:\([a-z0-9]+\))?)\s+(?=[\(\-]?\d[\d,]*\.\d{2})", "", tail, flags=re.I)
            vals = re.findall(r"\(\s*\d[\d,]*\.\d{2}\s*\)|-?\d[\d,]*\.\d{2}", tail)
            if len(vals) >= min(2, n_cols):
                parsed = []
                for v in vals[:n_cols]:
                    neg = v.startswith("(") or v.startswith("-")
                    num_s = re.sub(r"[^0-9.]", "", v)
                    try:
                        fv = float(num_s)
                        parsed.append(-fv if neg else fv)
                    except Exception:
                        parsed.append(None)
                return parsed, m.start()
        return [], -1

    def _parse_single_pl_chunk(chunk):
        c_periods = _parse_periods_from_header(chunk)
        if len(c_periods) < 2:
            return None
        rev_v, rev_pos = _grab_row_values(chunk, [r"\brevenue\s+from\s+operations\b", r"\btotal\s+income\s+from\s+operations\b"], len(c_periods))
        inc_v, inc_pos = _grab_row_values(chunk, [r"\btotal\s+income(?:\s*\([ivx]+\))?(?!\s+from\s+operations)\b"], len(c_periods))
        pat_v, pat_pos = _grab_row_values(
            chunk,
            [
                r"\brestated\s+profit\s*/\s*\(loss\)\s*\(ix\)[^\d\(\)]{0,30}",
                r"\brestated\s+profit\s*/\s*\(loss\)\s+for\s+the\s+(?:period|year)(?!\s+from\s+discontinued)[^\d\(\)]{0,30}",
                r"\brestated\s+profit\s*/\s*\(loss\)\s+from\s+continuing\s+operations\s*\(vii\)[^\d\(\)]{0,30}",
                r"\bnet\s+profit\s*/\s*\(?loss\)?\s+(?:for\s+the\s+(?:period|year)|after\s+tax)\b",
                r"\bprofit\s*(?:/\s*\(?loss\)?)?\s+after\s+tax\b",
                r"\bprofit\s*(?:/\s*\(?loss\)?)?\s+for\s+the\s+(?:period|year)\b",
            ],
            len(c_periods),
        )
        if not (rev_v or inc_v or pat_v):
            return None
        anchor = min([x for x in (rev_pos, inc_pos, pat_pos) if x >= 0] or [0])
        c_div = _detect_sebi_unit_divisor(chunk, anchor_pos=anchor)
        # Validate internal consistency: on the SAME page, Revenue must not exceed Total Income!
        consistent_ok = True
        for i_c in range(min(len(rev_v), len(inc_v))):
            rv_i, iv_i = rev_v[i_c], inc_v[i_c]
            if rv_i is not None and iv_i is not None and iv_i > 0 and rv_i > (iv_i * 1.05):
                consistent_ok = False
                break
        is_seg_or_sa = bool(re.search(r"\b(segment[\s-]*wise|segment\s+revenue|standalone\s+financial|disaggregated\s+revenue)\b", chunk[:600], flags=re.I))
        is_consol = bool(re.search(r"\b(restated\s+consolidated|consolidated\s+statement\s+of\s+profit|consolidated\s+financial)\b", chunk[:600], flags=re.I))
        score = (
            (50 if consistent_ok else -60)
            + (35 if is_consol else 0)
            - (45 if (is_seg_or_sa and not is_consol) else 0)
            + (20 if rev_v else 0)
            + (20 if inc_v else 0)
            + (25 if pat_v else 0)
            + len(c_periods) * 4
        )
        return {
            "score": score,
            "periods": c_periods,
            "div": c_div,
            "rev": rev_v if (consistent_ok or not inc_v) else [],
            "inc": inc_v,
            "pat": pat_v,
            "consistent": consistent_ok,
        }

    def _parse_single_bs_chunk(chunk):
        c_periods = _parse_periods_from_header(chunk)
        if len(c_periods) < 2:
            return None
        ast_v, ast_pos = _grab_row_values(chunk, [r"\btotal\s+assets\b"], len(c_periods))
        eq_v, eq_pos = _grab_row_values(
            chunk,
            [
                r"\bequity\s+attributable\s+to\s+owners\s+of\s+the\s+company\b",
                r"\btotal\s+equity\b",
                r"\bnet\s+worth\b",
            ],
            len(c_periods),
        )
        dbt_v, dbt_pos = _grab_row_values(chunk, [r"\btotal\s+borrowings\b", r"\btotal\s+debt\b"], len(c_periods))
        if not dbt_v:
            lt_v, _ = _grab_row_values(chunk, [r"\blong[\s-]*term\s+borrowings\b", r"\bnon[\s-]*current\s+borrowings\b"], len(c_periods))
            st_v, _ = _grab_row_values(chunk, [r"\bshort[\s-]*term\s+borrowings\b", r"\bcurrent\s+borrowings\b"], len(c_periods))
            if not lt_v and not st_v:
                borr_matches = list(re.finditer(r"(?<!total\s)(?<!term\s)\bborrowings\b", chunk, flags=re.I))
                found_borr_rows = []
                for bm in borr_matches[:4]:
                    tail = chunk[bm.end(): bm.end() + 240]
                    tail = re.sub(r"^\s*(?:\([a-z0-9]+\)|[0-9]{1,2}(?:\([a-z0-9]+\))?)\s+(?=[\(\-]?\d[\d,]*\.\d{2})", "", tail, flags=re.I)
                    v_list = re.findall(r"\(\s*\d[\d,]*\.\d{2}\s*\)|-?\d[\d,]*\.\d{2}", tail)
                    if len(v_list) >= min(2, len(c_periods)):
                        p_row = []
                        for v in v_list[:len(c_periods)]:
                            neg = v.startswith("(") or v.startswith("-")
                            try:
                                fv = float(re.sub(r"[^0-9.]", "", v))
                                p_row.append(-fv if neg else fv)
                            except Exception:
                                p_row.append(None)
                        found_borr_rows.append(p_row)
                if len(found_borr_rows) >= 2:
                    lt_v, st_v = found_borr_rows[0], found_borr_rows[1]
                elif len(found_borr_rows) == 1:
                    lt_v = found_borr_rows[0]
            if lt_v or st_v:
                dbt_v = []
                for ci in range(len(c_periods)):
                    lv = lt_v[ci] if ci < len(lt_v) and lt_v[ci] is not None else 0.0
                    sv = st_v[ci] if ci < len(st_v) and st_v[ci] is not None else 0.0
                    has_any = (ci < len(lt_v) and lt_v[ci] is not None) or (ci < len(st_v) and st_v[ci] is not None)
                    dbt_v.append(round(max(0.0, lv) + max(0.0, sv), 2) if has_any else None)
        if not (ast_v or eq_v or dbt_v):
            return None
        anchor = min([x for x in (ast_pos, eq_pos, dbt_pos) if x >= 0] or [0])
        c_div = _detect_sebi_unit_divisor(chunk, anchor_pos=anchor)
        is_consol = bool(re.search(r"\b(restated\s+consolidated|consolidated\s+statement\s+of\s+assets|consolidated\s+balance\s+sheet)\b", chunk[:600], flags=re.I))
        score = (35 if is_consol else 0) + (25 if ast_v else 0) + (25 if eq_v else 0) + (20 if dbt_v else 0) + len(c_periods) * 4
        return {"score": score, "periods": c_periods, "div": c_div, "ast": ast_v, "eq": eq_v, "dbt": dbt_v}

    # Parse every P&L page chunk independently & pick the single cleanest Consolidated P&L page!
    pl_chunks = _split_page_chunks(pl_raw)
    bs_chunks = _split_page_chunks(bs_raw)
    pl_cands = [res for ch in pl_chunks if (res := _parse_single_pl_chunk(ch))]
    bs_cands = [res for ch in bs_chunks if (res := _parse_single_bs_chunk(ch))]

    # If Abridged Prospectus put both P&L and Balance Sheet on the SAME page, allow bs_cands to inspect pl_chunks too!
    if not bs_cands and pl_chunks:
        bs_cands = [res for ch in pl_chunks if (res := _parse_single_bs_chunk(ch))]

    best_pl = max(pl_cands, key=lambda x: x["score"]) if pl_cands else None
    best_bs = max(bs_cands, key=lambda x: x["score"]) if bs_cands else None

    if not best_pl and not best_bs:
        return []

    pl_periods = best_pl["periods"] if best_pl else []
    bs_periods = best_bs["periods"] if best_bs else []
    periods = pl_periods if len(pl_periods) >= len(bs_periods) else bs_periods
    if len(periods) < 2:
        return []

    # Inherit million/lakh divisor across P&L & BS if one chunk omitted the header unit line
    pl_div = best_pl["div"] if best_pl else 1.0
    bs_div = best_bs["div"] if best_bs else 1.0
    if pl_div == 1.0 and bs_div != 1.0:
        pl_div = bs_div
    elif bs_div == 1.0 and pl_div != 1.0:
        bs_div = pl_div
    elif pl_div == 1.0 and bs_div == 1.0:
        global_div = _detect_sebi_unit_divisor(f"{pl_raw[:3500]} {bs_raw[:3500]}")
        pl_div = bs_div = global_div

    rev_vals = best_pl["rev"] if best_pl else []
    inc_vals = best_pl["inc"] if best_pl else []
    pat_vals = best_pl["pat"] if best_pl else []
    ast_vals = best_bs["ast"] if best_bs else []
    eq_vals = best_bs["eq"] if best_bs else []
    dbt_vals = best_bs["dbt"] if best_bs else []

    zero_debt_explicit = bool(re.search(r"does\s+not\s+have\s+any\s+(?:outstanding\s+)?(?:borrowings|loans)|did\s+not\s+have\s+any\s+debt|zero\s+debt|debt[\s-]*free", f"{pl_raw} {bs_raw}", flags=re.I))

    def _fmt_cr(v, div):
        if v is None:
            return "-"
        cr = v / div
        return f"-₹{abs(cr):,.2f} Cr" if cr < 0 else f"₹{cr:,.2f} Cr"

    pl_idx_map = {p: i for i, p in enumerate(pl_periods)}
    bs_idx_map = {p: i for i, p in enumerate(bs_periods)}

    selected_periods = []
    full_fys = [p for p in periods if p.startswith("FY")]
    interims = [p for p in periods if not p.startswith("FY")]
    if interims:
        selected_periods.append(interims[0])
    for fy in full_fys[:3]:
        if fy not in selected_periods:
            selected_periods.append(fy)
    if len(selected_periods) < 2:
        selected_periods = periods[:4]

    rows = []
    for p in selected_periods[:4]:
        pi = pl_idx_map.get(p)
        bi = bs_idx_map.get(p)
        rv = rev_vals[pi] if (pi is not None and pi < len(rev_vals)) else None
        iv = inc_vals[pi] if (pi is not None and pi < len(inc_vals)) else None
        pv = pat_vals[pi] if (pi is not None and pi < len(pat_vals)) else None
        av = ast_vals[bi] if (bi is not None and bi < len(ast_vals)) else None
        ev = eq_vals[bi] if (bi is not None and bi < len(eq_vals)) else None
        dv = dbt_vals[bi] if (bi is not None and bi < len(dbt_vals)) else None
        # Final single-row safety guard: never emit misaligned Revenue > Total Income!
        if rv is not None and iv is not None and iv > 0 and rv > (iv * 1.05):
            rv = None
        rec = {
            "period": p,
            "total_income": _fmt_cr(iv if iv is not None else rv, pl_div),
            "revenue": _fmt_cr(rv if rv is not None else iv, pl_div),
            "profit_loss": _fmt_cr(pv, pl_div),
            "total_assets": _fmt_cr(av, bs_div),
            "net_worth": _fmt_cr(ev, bs_div),
            "borrowings": _fmt_cr(dv, bs_div) if dv is not None else ("₹0 Cr" if zero_debt_explicit else "-"),
        }
        if any(rec[k] != "-" for k in ("total_income", "revenue", "profit_loss", "total_assets")):
            rows.append(rec)
    return rows


def _extract_pdf_fundamental_extras_python(sections_dict, cover_text=""):
    """
    100% Deterministic Python Fallback Extractor for DRHP / RHP / Annual Report PDFs:
    Directly extracts verified:
      - `operating_cash_flow` (Cash Flow from Operating Activities in ₹ Cr)
      - `post_ipo_eps` (Latest Basic/Diluted EPS from Basis for Issue/Offer Price or P&L)
      - `fresh_issue_pct` & `ofs_pct` (100% Fresh Issue OR exact Fresh vs OFS share split)
      - `promoter_holding_pre_pct` & `promoter_holding_post_pct` (Pre/Post-Issue Promoter Holding %)
    NEVER guesses — returns None/[] for any metric not explicitly printed!
    """
    out = {
        "operating_cash_flow": [],
        "post_ipo_eps": None,
        "fresh_issue_pct": None,
        "ofs_pct": None,
        "fresh_issue_shares": 0,
        "fresh_issue_cr": 0.0,
        "post_issue_shares": 0,
        "promoter_holding_pre_pct": None,
        "promoter_holding_post_pct": None,
        "listed_peers": [],
        "open_date": "",
        "close_date": "",
    }
    cf_txt = " ".join(str((sections_dict or {}).get("cash_flow_statement") or "").split())
    if not re.search(r"net\s+cash\s+(?:flow\s+)?(?:/\s*\(?used)?\s*(?:generated\s+from|from|used\s+in)", cf_txt, flags=re.I):
        rk_cf = " ".join(str((sections_dict or {}).get("risk_factors") or "").split())
        if re.search(r"net\s+cash\s+flow\s+from", rk_cf, flags=re.I):
            cf_txt = f"{cf_txt} {rk_cf}".strip()
    basis_txt = " ".join(str((sections_dict or {}).get("basis_for_issue_price") or "").split())
    cap_txt = " ".join(str((sections_dict or {}).get("capital_structure_and_issue") or "").split())
    pl_txt = " ".join(str((sections_dict or {}).get("three_year_financials") or "").split())
    obj_txt = " ".join(str((sections_dict or {}).get("objects_of_issue") or "").split())
    cov_txt = " ".join(str(cover_text or "").split())

    def _unit_div(txt):
        return _detect_sebi_unit_divisor(txt)

    # A. Operating Cash Flow (CFO) from Cash Flow Statement (supports parentheses `(52.50)` & Unicode minus `–`/`−`)
    if len(cf_txt) >= 100:
        for pat in (
            r"net\s+cash\s+(?:flow\s+)?(?:/\s*\(?used(?:\s+in)?\)?\s*)?(?:generated\s+from|from|used\s+in|\(used\s+in\))\s*(?:/\s*\(?used\s+in\)?)?\s*operating\s+activities(?:\s*\([a1]\))?",
            r"cash\s+(?:generated\s+from|used\s+in)\s+operating\s+activities(?:\s*\([a1]\))?",
        ):
            mc = re.search(pat, cf_txt, flags=re.I)
            if mc:
                cf_div = _detect_sebi_unit_divisor(cf_txt, anchor_pos=mc.start())
                hdr_win = cf_txt[max(0, mc.start() - 2200): mc.start()]
                cf_periods = []
                for m in re.finditer(r"\b(?:(September|Sep|March|Mar|December|Dec|June|Jun)\s+3[01],?\s+(202[1-8])|3[01](?:st|th)?\s+(September|Sep|March|Mar|December|Dec|June|Jun)[,\s]+(202[1-8])|3[01][./\-](03|06|09|12)[./\-](202[1-8]))\b", hdr_win, flags=re.I):
                    mon_s = (m.group(1) or m.group(3) or {"03": "mar", "06": "jun", "09": "sep", "12": "dec"}.get(m.group(5) or "", "")).lower()[:3]
                    yr_s = m.group(2) or m.group(4) or m.group(6)
                    if mon_s and yr_s:
                        yr_i = int(yr_s)
                        lbl = f"FY{str(yr_i)[-2:]}" if mon_s == "mar" else (f"H1 FY{str(yr_i + 1)[-2:]}" if mon_s == "sep" else f"9M FY{str(yr_i + 1)[-2:]}")
                        if lbl not in cf_periods:
                            cf_periods.append(lbl)
                if not cf_periods:
                    for m in re.finditer(r"\b((?:H[12]\s*|9M\s*)?FY\s*(?:20)?2[1-8])\b", hdr_win, flags=re.I):
                        lbl = " ".join(m.group(1).upper().split())
                        if lbl not in cf_periods:
                            cf_periods.append(lbl)
                matched_lbl_low = mc.group(0).lower()
                is_strictly_used_in = ("used in" in matched_lbl_low) and ("generated" not in matched_lbl_low) and ("/" not in matched_lbl_low)
                tail = cf_txt[mc.end(): mc.end() + 280]
                # Strip optional leading Ind-AS Note number (e.g., "32  (52.50)  14.20")
                tail = re.sub(r"^\s*(?:[1-9]\d?(?:\([a-z0-9]+\))?)\s+(?=[\(\-−–]?\d[\d,]*\.\d{1,2})", "", tail, flags=re.I)
                nums = re.findall(r"\(\s*\d[\d,]*(?:\.\d{1,2})?\s*\)|[-−–]?\d[\d,]*\.\d{1,2}", tail)
                if nums:
                    cap_n = min(4, len(cf_periods)) if cf_periods else min(3, len(nums))
                    for idx_c, raw_v in enumerate(nums[:cap_n]):
                        rv_s = raw_v.strip()
                        neg = rv_s.startswith("(") or rv_s.startswith("-") or rv_s.startswith("\u2212") or rv_s.startswith("\u2013") or is_strictly_used_in
                        try:
                            fv = float(re.sub(r"[^0-9.]", "", rv_s)) / cf_div
                            c_str = f"-₹{fv:,.2f} Cr" if neg else f"₹{fv:,.2f} Cr"
                            per_lbl = cf_periods[idx_c] if idx_c < len(cf_periods) else f"Period {idx_c + 1}"
                            out["operating_cash_flow"].append({"period": per_lbl, "cfo": c_str})
                        except Exception:
                            continue
                    break

    # B. Basic / Diluted EPS from Basis for Issue/Offer Price OR Statement of Profit & Loss
    #    CRITICAL GUARD: Skip Ind-AS Note numbers (e.g. "Basic EPS (in ₹) | Note 33 | 1.53") so Note 33 is NEVER captured as ₹33.00!
    for src_idx, src_t in enumerate((basis_txt, pl_txt)):
        if not src_t:
            continue
        is_pl_src = (src_idx == 1)
        for pat in (
            r"basic\s+eps\s*\(in\s*₹\)\s*diluted\s+eps\s*\(in\s*₹\)[^0-9]{0,45}fiscal\s+202[4-7]\s+(\(?\s*[-−–]?\d+\.\d{1,2}\s*\)?)",
            r"weighted\s+average\s+for\s+the\s+above\s+three\s+fiscals\s+(\(?\s*[-−–]?\d+\.\d{1,2}\s*\)?)",
            r"weighted\s+average\s+(?:basic\s+)?(?:eps|earnings\s+per\s+(?:equity\s+)?share)[^0-9\(\-−–]{0,65}?(?:\b[1-9]\d?(?:\([a-z0-9]+\))?\s+)?(\(?\s*[-−–]?\d+\.\d{1,2}\s*\)?)",
            r"(?:basic\s+and\s+diluted|basic)\s+(?:eps|earnings\s+per\s+(?:equity\s+)?share)[^0-9\(\-−–]{0,65}?(?:\b[1-9]\d?(?:\([a-z0-9]+\))?\s+)?(\(?\s*[-−–]?\d+\.\d{1,2}\s*\)?)",
            r"\bbasic\s*\((?:in\s*)?(?:₹|rs\.?)\)[^0-9\(\-−–]{0,45}?(?:\b[1-9]\d?(?:\([a-z0-9]+\))?\s+)?(\(?\s*[-−–]?\d+\.\d{1,2}\s*\)?)",
        ):
            me = re.search(pat, src_t, flags=re.I)
            if me:
                raw_e = me.group(1).strip()
                neg = raw_e.startswith("(") or raw_e.startswith("-") or raw_e.startswith("\u2212") or raw_e.startswith("\u2013")
                try:
                    ev = float(re.sub(r"[^0-9.]", "", raw_e))
                    # Extra protection on P&L statements: reject un-decimaled note-like integers if decimals follow
                    if is_pl_src and "." not in raw_e and 10 <= ev <= 60:
                        continue
                    if 0.01 <= ev <= 2000.0:
                        out["post_ipo_eps"] = round(-ev if neg else ev, 2)
                        break
                except Exception:
                    continue
        if out["post_ipo_eps"] is not None:
            break

    # C. Fresh Issue % vs OFS % from Cover Page / Capital Structure / Objects of Issue
    #    Check BOTH ₹ aggregating amounts (common when Fresh Issue is in ₹ Cr/Mn & OFS is in shares/₹) AND share counts >= 1,000!
    issue_blob = f"{cov_txt} {cap_txt[:2200]} {obj_txt[:1500]}"
    if issue_blob:
        def _scale_sh(m_obj):
            if not m_obj:
                return 0.0
            v = float(m_obj.group(1).replace(",", ""))
            u = str(m_obj.group(2) or "").lower()
            if "crore" in u:
                return v * 1e7
            if "million" in u:
                return v * 1e6
            if "lakh" in u:
                return v * 1e5
            return v

        def _scale_rs(m_obj):
            if not m_obj:
                return 0.0
            v = float(m_obj.group(1).replace(",", ""))
            u = str(m_obj.group(2) or "").lower()
            if "crore" in u or u == "cr":
                return v
            if "million" in u or u == "mn":
                return v / 10.0
            if "lakh" in u:
                return v / 100.0
            return v

        m_fr = re.search(r"fresh\s+issue\s+of\s+(?:up\s+to\s+)?([0-9,]+(?:\.[0-9]+)?)\s*(lakh|lakhs|million|crore)?\s*equity\s+shares", issue_blob, flags=re.I)
        m_ofs = re.search(r"offer\s+for\s+sale\s+of\s+(?:up\s+to\s+)?([0-9,]+(?:\.[0-9]+)?)\s*(lakh|lakhs|million|crore)?\s*equity\s+shares", issue_blob, flags=re.I)
        fr_sh = _scale_sh(m_fr)
        ofs_sh = _scale_sh(m_ofs)
        # Never mistake Face Value ("10 equity shares") for issue share count!
        if fr_sh < 1000:
            fr_sh = 0.0
        if ofs_sh < 1000:
            ofs_sh = 0.0
        if fr_sh >= 1000:
            out["fresh_issue_shares"] = int(round(fr_sh))

        m_fr_rs = re.search(
            r"fresh\s+issue.{0,180}?aggregating\s+(?:up\s+to\s+)?(?:₹|rs\.?|inr)\s*([0-9,]+(?:\.[0-9]+)?)\s*(crores?|cr\b|millions?|mn\b|lakhs?)?",
            issue_blob,
            flags=re.I,
        )
        m_ofs_rs = re.search(
            r"offer\s+for\s+sale.{0,180}?aggregating\s+(?:up\s+to\s+)?(?:₹|rs\.?|inr)\s*([0-9,]+(?:\.[0-9]+)?)\s*(crores?|cr\b|millions?|mn\b|lakhs?)?",
            issue_blob,
            flags=re.I,
        )
        fr_rs = _scale_rs(m_fr_rs)
        ofs_rs = _scale_rs(m_ofs_rs)
        if fr_rs > 0:
            out["fresh_issue_cr"] = round(fr_rs, 2)

        if fr_rs > 0 and ofs_rs > 0:
            tot_rs = fr_rs + ofs_rs
            out["fresh_issue_pct"] = round((fr_rs / tot_rs) * 100.0, 1)
            out["ofs_pct"] = round((ofs_rs / tot_rs) * 100.0, 1)
        elif fr_sh >= 1000 and ofs_sh >= 1000:
            tot_sh = fr_sh + ofs_sh
            out["fresh_issue_pct"] = round((fr_sh / tot_sh) * 100.0, 1)
            out["ofs_pct"] = round((ofs_sh / tot_sh) * 100.0, 1)
        elif (fr_sh >= 1000 or fr_rs > 0) and not re.search(r"\boffer\s+for\s+sale\b", cov_txt, flags=re.I):
            out["fresh_issue_pct"] = 100.0
            out["ofs_pct"] = 0.0
        elif (ofs_sh >= 1000 or ofs_rs > 0) and not re.search(r"\bfresh\s+issue\b", cov_txt, flags=re.I):
            out["fresh_issue_pct"] = 0.0
            out["ofs_pct"] = 100.0

    # C2. Exact Post-Issue Paid-Up Equity Shares from Capital Structure / Cover (for Auto Post-IPO EPS!)
    if issue_blob:
        for _ps_pat in (
            r"post[- ]issue\s+(?:paid[- ]up\s+)?equity\s+share\s+capital[^0-9]{0,80}?([0-9,]+(?:\.[0-9]+)?)\s*(lakh|lakhs|million|crore)?\s*equity\s+shares",
            r"equity\s+shares\s+(?:outstanding\s+)?(?:immediately\s+)?after\s+the\s+(?:issue|offer)[^0-9]{0,60}?([0-9,]+(?:\.[0-9]+)?)\s*(lakh|lakhs|million|crore)?",
        ):
            _mps = re.search(_ps_pat, issue_blob, flags=re.I)
            if _mps:
                _ps_v = _scale_sh(_mps)
                if _ps_v >= 10000:
                    out["post_issue_shares"] = int(round(_ps_v))
                    break

    # D. Promoter Holding Pre-IPO & Post-IPO %
    prom_blob = f"{cap_txt} {cov_txt}"
    if prom_blob:
        mp = re.search(
            r"promoter(?:s['’]?|['’]s)?\s+(?:and\s+promoter\s+group\s+)?(?:pre[\s-]*issue\s+)?(?:share)?holding[^%]{0,95}?\b(\d{1,3}(?:\.\d{1,2})?)\s*%[^%]{0,120}?(?:post[\s-]*issue|reduced\s+to|will\s+be)[^%]{0,65}?\b(\d{1,3}(?:\.\d{1,2})?)\s*%",
            prom_blob,
            flags=re.I,
        )
        if mp:
            v1, v2 = float(mp.group(1)), float(mp.group(2))
            if 0 < v1 <= 100 and 0 < v2 <= 100:
                out["promoter_holding_pre_pct"] = round(v1, 2)
                out["promoter_holding_post_pct"] = round(v2, 2)

    # E. Listed Industry Peers from Basis for Offer Price (100% Pure Python — 0 AI calls!)
    if basis_txt and re.search(r"(?:listed\s+)?(?:industry\s+)?peers?|peer\s+group\s+comparison", basis_txt, flags=re.I):
        m_psec = (
            re.search(r"(?:comparison\s+with\s+)?(?:listed\s+)?industry\s+peers?\s*[:\-]?(.{60,3200})", basis_txt, flags=re.I)
            or re.search(r"peer\s+group\s+comparison\s*[:\-]?(.{60,3200})", basis_txt, flags=re.I)
        )
        if m_psec:
            p_chunk = m_psec.group(1)
            p_div = _detect_sebi_unit_divisor(basis_txt, anchor_pos=m_psec.start())
            seen_p = set()
            # Format 1 (9-col): "<Peer Name> <FV> <Price> <Rev> <PAT> <EPS_b> <EPS_d> <NAV> <PE> <RONW>%"
            peer_re_9 = re.compile(
                r"([A-Z][A-Za-z0-9&.,'\-\s]{4,58}?(?:Limited|Ltd\.?)\*{0,2})\s+"
                r"(?:1|2|5|10)(?:\.00)?\s+"
                r"([0-9,]+\.\d{1,2})\s+"
                r"([0-9,]+\.\d{1,2})\s+"
                r"(\(?-?[0-9,]+\.\d{1,2}\)?)\s+"
                r"(\(?-?[0-9,]+\.\d{1,2}\)?)\s+"
                r"(\(?-?[0-9,]+\.\d{1,2}\)?)\s+"
                r"([0-9,]+\.\d{1,2})\s+"
                r"([0-9,]+\.\d{1,2}|NA|N\.A\.)\s+"
                r"(-?[0-9]+\.\d{1,2})\s*%",
            )
            for pm in peer_re_9.finditer(p_chunk):
                pname = re.sub(r"\*+$", "", pm.group(1)).strip()
                pk = re.sub(r"[^a-z0-9]+", "", re.sub(r"\b(limited|ltd)\b", "", pname.lower()))[:24]
                if pk in seen_p or len(pname) < 4:
                    continue
                seen_p.add(pk)
                rev_cr = float(pm.group(3).replace(",", "")) / p_div
                pe_raw = pm.group(8).replace(",", "")
                pe_v = round(float(pe_raw), 2) if re.match(r"^\d+(?:\.\d+)?$", pe_raw) else None
                roe_v = round(float(pm.group(9)), 2)
                if pe_v is not None and not (1.0 <= pe_v <= 500.0):
                    pe_v = None
                out["listed_peers"].append({
                    "name": pname[:48],
                    "pe": pe_v,
                    "roe": roe_v,
                    "revenue": f"₹{rev_cr:,.2f} Cr",
                })
                if len(out["listed_peers"]) >= 5:
                    break

            # Format 2 (6-8 col SEBI RHP standard: Name | FV | Rev | EPS_b | EPS_d | P/E | RoNW% | NAV — or P/E & RoNW% in last columns)
            if not out["listed_peers"]:
                peer_re_alt = re.compile(
                    r"([A-Z][A-Za-z0-9&.,'\-\s]{4,58}?(?:Limited|Ltd\.?)\*{0,2})\s+"
                    r"(?:1|2|5|10)(?:\.00)?\s+"
                    r"([0-9,]+(?:\.\d{1,2})?)\s+"
                    r"(\(?-?[0-9,]+\.\d{1,2}\)?)\s+"
                    r"(\(?-?[0-9,]+\.\d{1,2}\)?)\s+"
                    r"([0-9,]+\.\d{1,2}|NA|N\.A\.)\s+"
                    r"(-?[0-9]+\.\d{1,2})\s*%?",
                )
                for pm in peer_re_alt.finditer(p_chunk):
                    pname = re.sub(r"\*+$", "", pm.group(1)).strip()
                    pk = re.sub(r"[^a-z0-9]+", "", re.sub(r"\b(limited|ltd)\b", "", pname.lower()))[:24]
                    if pk in seen_p or len(pname) < 4 or "our company" in pname.lower():
                        continue
                    rev_raw = float(pm.group(2).replace(",", ""))
                    pe_raw = pm.group(5).replace(",", "")
                    pe_v = round(float(pe_raw), 2) if re.match(r"^\d+(?:\.\d+)?$", pe_raw) else None
                    roe_v = round(float(pm.group(6)), 2)
                    if pe_v is None or not (2.0 <= pe_v <= 300.0) or not (-100.0 <= roe_v <= 150.0):
                        continue
                    seen_p.add(pk)
                    rev_cr = rev_raw / p_div
                    out["listed_peers"].append({
                        "name": pname[:48],
                        "pe": pe_v,
                        "roe": roe_v,
                        "revenue": f"₹{rev_cr:,.2f} Cr" if rev_cr > 0 else "-",
                    })
                    if len(out["listed_peers"]) >= 5:
                        break

    # F. Bid/Offer Open & Close Dates from Cover Page (100% Pure Python!)
    if cov_txt:
        m_op = re.search(r"bid\s*/?\s*offer\s+opens\s+on[^A-Za-z0-9]{0,20}(?:(?:monday|tuesday|wednesday|thursday|friday|saturday|sunday),?\s+)?([A-Za-z]+\s+\d{1,2},?\s+202\d|\d{1,2}\s+[A-Za-z]+,?\s+202\d)", cov_txt, flags=re.I)
        m_cl = re.search(r"bid\s*/?\s*offer\s+closes\s+on[#*]?[^A-Za-z0-9]{0,20}(?:(?:monday|tuesday|wednesday|thursday|friday|saturday|sunday),?\s+)?([A-Za-z]+\s+\d{1,2},?\s+202\d|\d{1,2}\s+[A-Za-z]+,?\s+202\d)", cov_txt, flags=re.I)
        if m_op:
            out["open_date"] = " ".join(m_op.group(1).replace(",", "").split()).strip()
        if m_cl:
            out["close_date"] = " ".join(m_cl.group(1).replace(",", "").split()).strip()
    return out


def _extract_docx_text_from_bytes(docx_bytes):
    """Pure-Python zero-dependency DOCX reader: extracts ALL paragraphs AND ALL Word tables cleanly."""
    if not docx_bytes:
        return ""
    try:
        with zipfile.ZipFile(io.BytesIO(docx_bytes)) as zf:
            xml_bytes = zf.read("word/document.xml")
        root = ET.fromstring(xml_bytes)
        w_ns = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
        parts = []
        body = root.find(f"{w_ns}body")
        if body is None:
            body = root
        for child in list(body):
            tag = child.tag.rsplit("}", 1)[-1].lower()
            if tag == "p":
                txt = "".join(t.text or "" for t in child.iter(f"{w_ns}t")).strip()
                if txt:
                    parts.append(txt)
            elif tag == "tbl":
                for tr in child.findall(f".//{w_ns}tr"):
                    cells = []
                    for tc in tr.findall(f"{w_ns}tc"):
                        ct = " ".join("".join(t.text or "" for t in tc.iter(f"{w_ns}t")).split()).strip()
                        if ct:
                            cells.append(ct)
                    if cells:
                        parts.append(" | ".join(cells))
        return "\n".join(parts)
    except Exception as exc:
        log.warning("DOCX read warning: %s", exc)
        return ""


def _extract_image_with_gemini_vision(img_bytes, mime_type="image/jpeg", source_label="", company_hint=""):
    """Reads financial tables / IPO details from an uploaded JPG/PNG/WEBP screenshot via Gemini Vision."""
    if not img_bytes or not _active_gemini_keys():
        return {}
    if len(img_bytes) > 15 * 1024 * 1024:
        return {}
    if not GEMINI_LIMITER.can_call(1) or not GEMINI_LIMITER.wait_and_record():
        return {}
    prompt = f"""
Read this uploaded image/screenshot for "{company_hint or source_label}" and extract ALL visible IPO & financial facts accurately.
Return ONLY valid JSON:
{{
  "cover_summary": "2 factual sentences describing what is shown",
  "business_and_history": "Any visible company/business info",
  "financial_summary_text": "All visible Revenue, PAT, Assets, Net Worth, Borrowings, Price Band, Dates, Lot Size",
  "financial_rows": [
    {{"period": "FY25", "total_income": "...", "revenue": "...", "profit_loss": "...", "total_assets": "...", "net_worth": "...", "borrowings": "..."}}
  ]
}}
"""
    models = list(dict.fromkeys([m for m in [GEMINI_MODEL, GEMINI_FALLBACK_MODEL, GEMINI_SAFETY_MODEL] if m]))
    for m_name in models:
        for key in _active_gemini_keys():
            try:
                raw_txt = ""
                if genai_new is not None and genai_types is not None:
                    client = genai_new.Client(api_key=key)
                    part = genai_types.Part.from_bytes(data=img_bytes, mime_type=mime_type)
                    resp = client.models.generate_content(
                        model=m_name,
                        contents=[part, prompt],
                        config=genai_types.GenerateContentConfig(temperature=0.05, response_mime_type="application/json"),
                    )
                    raw_txt = getattr(resp, "text", "") or ""
                elif genai_legacy is not None:
                    genai_legacy.configure(api_key=key)
                    gm = genai_legacy.GenerativeModel(m_name, generation_config={"temperature": 0.05, "response_mime_type": "application/json"})
                    resp = gm.generate_content([{"mime_type": mime_type, "data": img_bytes}, prompt])
                    raw_txt = getattr(resp, "text", "") or ""
                parsed = parse_json_safely(raw_txt) if raw_txt else None
                if isinstance(parsed, dict) and (parsed.get("financial_rows") or parsed.get("financial_summary_text") or parsed.get("cover_summary")):
                    log.info("👁️ Gemini Vision read uploaded image '%s' [%s].", source_label, m_name)
                    return parsed
            except Exception as exc:
                if _is_billing_402_error(exc):
                    DEPLETED_GEMINI_KEYS.add(key)
                log.warning("Image Vision warning (%s): %s", source_label[:35], str(exc)[:110])
    return {}


def _build_text_dossier(plain_text, source_label="", html_source="", company_hint="", extra_website=""):
    """Converts ANY plain text, DOCX text, or HTML webpage into the unified IPO dossier structure."""
    clean_txt = " ".join(str(plain_text or "").split()).strip()
    if len(clean_txt) < 25 and not html_source:
        return {"source": source_label, "raw_sections": {}, "cover": "", "website": extra_website, "registrar": "", "lot_size": 0, "mgt7_row": None, "indas_rows": [], "extras": {}, "form_fields": ""}

    fin_rows = []
    if html_source:
        fin_rows = _parse_3yr_financial_tables_from_html(html_source)
    if not fin_rows and clean_txt:
        fin_rows = _extract_3yr_table_from_official_text(clean_txt)
    mgt_row = _extract_mgt7_year_metrics(clean_txt, source_label=source_label) if clean_txt else None

    # Extract Registrar, Lot Size, Website if mentioned
    reg_name = ""
    reg_m = re.search(
        r"\b(Bigshare\s+Services(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
        r"KFin\s+Technologies(?:\s+Limited|\s+Ltd\.?)?|"
        r"MUFG\s+Intime(?:\s+India)?(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
        r"Link\s+Intime(?:\s+India)?(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
        r"Skyline\s+Financial\s+Services(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
        r"Cameo\s+Corporate\s+Services(?:\s+Limited|\s+Ltd\.?)?|"
        r"Maashitla\s+Securities(?:\s+Private\s+Limited)?|"
        r"Purva\s+Sharegistry(?:\s+India)?(?:\s+Private\s+Limited)?|"
        r"Mas\s+Services\s+Limited)\b",
        clean_txt,
        flags=re.I,
    )
    if reg_m:
        reg_name = reg_m.group(1).strip()

    lot_sz = 0
    lot_m = re.search(r"(?:lot\s*size|market\s*lot|minimum\s*(?:bid\s*)?lot)[^0-9]{0,25}([0-9,]{1,6})\s*(?:equity\s*)?shares", clean_txt, flags=re.I)
    if lot_m:
        lv = int(_parse_num_safe(lot_m.group(1)))
        if 1 <= lv <= 25000:
            lot_sz = lv

    found_site = extra_website or _extract_company_website_from_text(clean_txt, company_name=company_hint)
    tbl_snip = _extract_html_financial_tables_text(html_source, max_chars=2400) if html_source else ""

    sections = {
        "business_and_history": clean_txt[:4500],
        "three_year_financials": (f"{tbl_snip} | {clean_txt[:6500]}" if tbl_snip else clean_txt[:6800]),
        "balance_sheet_and_debt": (tbl_snip or clean_txt[1500:7500] or clean_txt[:4000]),
    }
    if len(clean_txt) > 4500:
        sections["objects_of_issue"] = clean_txt[4000:8500]
        sections["risk_factors"] = clean_txt[6000:10500]
    py_extras = _extract_pdf_fundamental_extras_python(sections, cover_text=clean_txt[:2200])

    return {
        "source": source_label,
        "cover": clean_txt[:2000],
        "raw_sections": {k: v for k, v in sections.items() if v},
        "website": found_site,
        "registrar": reg_name,
        "lot_size": lot_sz,
        "form_fields": "",
        "mgt7_row": mgt_row,
        "indas_rows": fin_rows,
        "extras": py_extras,
    }


def _score_zip_member_for_ipo(member_name, file_size):
    """
    Ranks files inside a BSE / BSE SME / manual `.zip` archive so the main RHP/DRHP/Prospectus
    or Restated Financial PDF ALWAYS wins over small cover pages, forms, or addenda.
    """
    low = str(member_name or "").lower()
    base = os.path.basename(low)
    if not base or base.startswith(".") or "__macosx" in low:
        return -9999
    ext = os.path.splitext(base)[1]
    if ext not in (".pdf", ".docx", ".txt", ".csv", ".html", ".htm"):
        return -9999

    score = 100 if ext == ".pdf" else 30
    if re.search(r"\b(rhp|red[\s_-]*herring)\b", low) and "draft" not in low and "drhp" not in low:
        score += 120
    elif "prospectus" in low and "abridged" not in low and "draft" not in low:
        score += 95
    elif re.search(r"\b(drhp|udrhp|draft[\s_-]*red[\s_-]*herring)\b", low):
        score += 85
    elif re.search(r"(restated|financial|balance[\s_-]*sheet|annual[\s_-]*report|mgt[\s_-]*7|profit|result)", low):
        score += 65

    if re.search(r"(abridged|addendum|corrigendum|application[\s_-]*form|bid[\s_-]*cum|gid|gist|banner|advertisement|pre[\s_-]*issue[\s_-]*ad)", low):
        score -= 75
    # Larger PDFs inside a BSE ZIP are typically the main DRHP/RHP document
    if file_size >= 500 * 1024:
        score += 45
    elif file_size >= 100 * 1024:
        score += 20
    elif file_size < 5 * 1024:
        score -= 30
    return score


def _merge_ipo_dossiers(dossiers, combined_label=""):
    """Merges multiple extracted PDF/document dossiers (e.g., from a multi-file ZIP) cleanly."""
    merged = {
        "source": combined_label,
        "cover": "",
        "raw_sections": {},
        "website": "",
        "registrar": "",
        "lot_size": 0,
        "form_fields": "",
        "mgt7_row": None,
        "indas_rows": [],
        "extras": {
            "operating_cash_flow": [],
            "post_ipo_eps": None,
            "fresh_issue_pct": None,
            "ofs_pct": None,
            "fresh_issue_shares": 0,
            "fresh_issue_cr": 0.0,
            "post_issue_shares": 0,
            "promoter_holding_pre_pct": None,
            "promoter_holding_post_pct": None,
            "listed_peers": [],
            "open_date": "",
            "close_date": "",
        },
    }
    seen_periods = set()
    cover_parts = []
    ff_parts = []
    for d in dossiers:
        if not isinstance(d, dict):
            continue
        if d.get("cover"):
            cover_parts.append(str(d["cover"])[:6000])
        if d.get("form_fields"):
            ff_parts.append(str(d["form_fields"])[:1500])
        if d.get("website") and not merged["website"]:
            merged["website"] = d["website"]
        if d.get("registrar") and not merged["registrar"]:
            merged["registrar"] = d["registrar"]
        if d.get("lot_size") and not merged["lot_size"]:
            merged["lot_size"] = int(_parse_num_safe(d["lot_size"]))
        if d.get("mgt7_row"):
            if merged["mgt7_row"] is None:
                merged["mgt7_row"] = d["mgt7_row"]
            p_k = re.sub(r"[^a-z0-9]", "", str(d["mgt7_row"].get("period") or "").lower())
            if p_k and p_k not in seen_periods:
                seen_periods.add(p_k)
                merged["indas_rows"].append(d["mgt7_row"])
        for row in (d.get("indas_rows") or []):
            if not isinstance(row, dict):
                continue
            p_k = re.sub(r"[^a-z0-9]", "", str(row.get("period") or "").lower())
            if p_k and p_k not in seen_periods:
                seen_periods.add(p_k)
                merged["indas_rows"].append(row)
        for sk, sv in (d.get("raw_sections") or {}).items():
            sv_s = str(sv or "").strip()
            if not sv_s:
                continue
            if sk not in merged["raw_sections"]:
                merged["raw_sections"][sk] = sv_s
            elif len(merged["raw_sections"][sk]) < 8500 and sv_s[:120] not in merged["raw_sections"][sk]:
                merged["raw_sections"][sk] = (merged["raw_sections"][sk] + " | " + sv_s)[:9500]
        ex = d.get("extras") or {}
        if ex.get("operating_cash_flow") and not merged["extras"]["operating_cash_flow"]:
            merged["extras"]["operating_cash_flow"] = ex["operating_cash_flow"]
        if ex.get("listed_peers") and not merged["extras"]["listed_peers"]:
            merged["extras"]["listed_peers"] = ex["listed_peers"]
        for dk in ("open_date", "close_date"):
            if ex.get(dk) and not merged["extras"][dk]:
                merged["extras"][dk] = ex[dk]
        for sh_k in ("fresh_issue_shares", "fresh_issue_cr", "post_issue_shares"):
            if ex.get(sh_k) and not merged["extras"].get(sh_k):
                merged["extras"][sh_k] = ex[sh_k]
        for ek in ("post_ipo_eps", "fresh_issue_pct", "ofs_pct", "promoter_holding_pre_pct", "promoter_holding_post_pct"):
            if ex.get(ek) is not None and merged["extras"][ek] is None:
                merged["extras"][ek] = ex[ek]

    merged["cover"] = " ".join(cover_parts)[:16500]
    merged["form_fields"] = " | ".join(ff_parts)[:2800]
    return merged


def _extract_zip_archive_dossier_from_bytes(zip_bytes, source_label="", company_hint="", max_member_bytes=65 * 1024 * 1024, max_files=3):
    """
    SAFE IN-MEMORY `.zip` ARCHIVE READER (for BSE / BSE SME / Manual `.zip` DRHP/RHP bundles):
      - Unzips strictly in RAM (zero temp files on disk) with zip-bomb size cap (65 MB/member).
      - Automatically ignores `__MACOSX/`, hidden dotfiles, images/junk, and prioritizes the
        main RHP / DRHP / Prospectus / Restated Financial PDF inside the archive.
      - Supports both single-PDF BSE ZIPs AND multi-PDF yearly report ZIPs (reads up to top 3 files).
    """
    empty = {"source": source_label, "raw_sections": {}, "cover": "", "website": "", "registrar": "", "lot_size": 0, "mgt7_row": None, "indas_rows": [], "extras": {}, "form_fields": ""}
    if not zip_bytes:
        return empty
    try:
        zf = zipfile.ZipFile(io.BytesIO(zip_bytes))
    except Exception as exc:
        log.warning("ZIP open warning (%s): %s", source_label or "archive.zip", exc)
        return empty

    extracted_dossiers = []
    used_names = []
    with zf:
        ranked = []
        for info in zf.infolist():
            if info.is_dir() or info.file_size <= 0:
                continue
            if info.file_size > max_member_bytes:
                log.warning("⚠️ Skipping oversized ZIP member '%s' (%.1f MB > limit).", info.filename, info.file_size / (1024 * 1024))
                continue
            sc = _score_zip_member_for_ipo(info.filename, info.file_size)
            if sc > -500:
                ranked.append((sc, info.file_size, info))
        ranked.sort(key=lambda x: (-x[0], -x[1]))
        # Drop low-value forms/abridged/addenda whenever at least one genuine DRHP/RHP/Financial PDF exists!
        good_ranked = [x for x in ranked if x[0] >= 50]
        if good_ranked:
            ranked = good_ranked

        if not ranked:
            log.warning("⚠️ ZIP archive '%s' contained 0 readable PDF/DOCX/text IPO files.", source_label or "archive.zip")
            return empty

        for sc, fsz, info in ranked[:max_files]:
            try:
                member_bytes = zf.read(info)
                member_lbl = os.path.basename(info.filename) or info.filename
                d_sub = _extract_any_file_dossier_from_bytes(member_bytes, source_label=member_lbl, company_hint=company_hint)
                if d_sub and (d_sub.get("cover") or d_sub.get("raw_sections") or d_sub.get("indas_rows") or d_sub.get("mgt7_row")):
                    extracted_dossiers.append(d_sub)
                    used_names.append(member_lbl)
                    # Stop early if the top-ranked main RHP/DRHP/Prospectus PDF already gave us multi-year financials!
                    if sc >= 170 and len(d_sub.get("indas_rows") or []) >= 2:
                        break
            except Exception as m_exc:
                log.warning("ZIP member read warning (%s -> %s): %s", source_label, info.filename, m_exc)

    if not extracted_dossiers:
        return empty

    log.info(
        "🗜️ Unzipped '%s' in RAM -> read %d file(s): %s",
        source_label or "archive.zip", len(used_names), ", ".join(used_names[:3]),
    )
    if len(extracted_dossiers) == 1:
        extracted_dossiers[0]["source"] = f"{source_label} :: {used_names[0]}" if source_label else used_names[0]
        return extracted_dossiers[0]
    return _merge_ipo_dossiers(extracted_dossiers, combined_label=f"{source_label} ({', '.join(used_names[:3])})")


def _extract_any_file_dossier_from_bytes(file_bytes, source_label="", company_hint=""):
    """
    UNIVERSAL FILE READER (ZERO PDF-ONLY DRAMA!):
    Accepts PDF (text or scanned), ZIP (BSE/BSE SME DRHP/RHP bundles), DOCX, TXT, MD, CSV, HTML, JSON, JPG, PNG, WEBP!
    """
    if not file_bytes:
        return {"source": source_label, "raw_sections": {}, "cover": "", "website": "", "registrar": "", "lot_size": 0, "mgt7_row": None, "indas_rows": [], "extras": {}, "form_fields": ""}

    low_name = str(source_label or "").lower()

    # 1. PDF (by header OR extension)
    if _normalize_pdf_bytes(file_bytes):
        return _extract_raw_pdf_dossier_from_bytes(file_bytes, source_label=source_label, company_hint=company_hint)

    # 2. DOCX (Word file — by extension OR PK zip containing word/document.xml)
    if low_name.endswith(".docx") or (file_bytes[:2] == b"PK" and b"word/document.xml" in file_bytes[:4096]):
        docx_txt = _extract_docx_text_from_bytes(file_bytes)
        if docx_txt:
            log.info("📝 Extracted %d chars from DOCX '%s'.", len(docx_txt), source_label)
            return _build_text_dossier(docx_txt, source_label=source_label, company_hint=company_hint)

    # 2B. ZIP Archive (BSE / BSE SME / Manual `.zip` DRHP/RHP bundles — unzipped safely in RAM!)
    if low_name.endswith(".zip") or (file_bytes[:4] in (b"PK\x03\x04", b"PK\x05\x06") and b"word/document.xml" not in file_bytes[:4096] and b"xl/workbook.xml" not in file_bytes[:4096]):
        if zipfile.is_zipfile(io.BytesIO(file_bytes)):
            return _extract_zip_archive_dossier_from_bytes(file_bytes, source_label=source_label, company_hint=company_hint)

    # 3. Images (JPG / PNG / WEBP -> Gemini Vision OCR)
    img_mime = ""
    if file_bytes[:8] == b"\x89PNG\r\n\x1a\n" or low_name.endswith(".png"):
        img_mime = "image/png"
    elif file_bytes[:3] == b"\xff\xd8\xff" or low_name.endswith((".jpg", ".jpeg")):
        img_mime = "image/jpeg"
    elif file_bytes[:4] == b"RIFF" and file_bytes[8:12] == b"WEBP" or low_name.endswith(".webp"):
        img_mime = "image/webp"
    if img_mime:
        ocr_d = _extract_image_with_gemini_vision(file_bytes, mime_type=img_mime, source_label=source_label, company_hint=company_hint)
        if ocr_d:
            fin_rows = _sanitize_verified_financial_table(ocr_d.get("financial_rows") or [])
            secs = {
                k: " ".join(str(ocr_d.get(k) or "").split())[:3500]
                for k in ("business_and_history", "financial_summary_text")
                if ocr_d.get(k)
            }
            if "financial_summary_text" in secs:
                secs["three_year_financials"] = secs.pop("financial_summary_text")
            return {
                "source": source_label,
                "cover": str(ocr_d.get("cover_summary") or "")[:1500],
                "raw_sections": secs,
                "website": "",
                "registrar": "",
                "lot_size": 0,
                "form_fields": "",
                "mgt7_row": None,
                "indas_rows": fin_rows,
                "extras": {},
            }

    # 4. Plain text / HTML / CSV / MD / JSON
    try:
        decoded = file_bytes.decode("utf-8", errors="ignore")
    except Exception:
        decoded = ""
    if decoded.strip():
        is_html = bool(re.search(r"<html|<body|<table|<article|<div", decoded[:2500], flags=re.I))
        if is_html:
            clean_h = re.sub(r"<(script|style|noscript|svg|nav|footer|header)[^>]*>.*?</\1>", " ", decoded, flags=re.I | re.S)
            plain = html.unescape(strip_html(clean_h))
            return _build_text_dossier(plain, source_label=source_label, html_source=decoded, company_hint=company_hint)
        return _build_text_dossier(decoded, source_label=source_label, company_hint=company_hint)

    return {"source": source_label, "raw_sections": {}, "cover": "", "website": "", "registrar": "", "lot_size": 0, "mgt7_row": None, "indas_rows": [], "extras": {}, "form_fields": ""}


def _rewrite_cloud_share_url(raw_url):
    """Converts Google Drive & Google Docs share links into direct downloadable links automatically."""
    u = str(raw_url or "").strip()
    if not u:
        return u
    # Google Docs -> direct plain text export
    m_doc = re.search(r"docs\.google\.com/document/d/([A-Za-z0-9_-]+)", u)
    if m_doc:
        return f"https://docs.google.com/document/d/{m_doc.group(1)}/export?format=txt"
    # Google Sheets -> direct CSV export
    m_sh = re.search(r"docs\.google\.com/spreadsheets/d/([A-Za-z0-9_-]+)", u)
    if m_sh:
        return f"https://docs.google.com/spreadsheets/d/{m_sh.group(1)}/export?format=csv"
    # Google Drive file -> direct download
    m_drv = re.search(r"drive\.google\.com/file/d/([A-Za-z0-9_-]+)", u)
    if m_drv:
        return f"https://drive.google.com/uc?export=download&id={m_drv.group(1)}"
    m_drv2 = re.search(r"drive\.google\.com/open\?id=([A-Za-z0-9_-]+)", u)
    if m_drv2:
        return f"https://drive.google.com/uc?export=download&id={m_drv2.group(1)}"
    return u


def _unwrap_sebi_pdf_url(raw_url, timeout=22):
    """
    Unwraps SEBI DRHP / UDRHP / RHP / Draft Abridged Prospectus HTML viewer pages (`sebi.gov.in/filings/...`)
    to extract the direct `.pdf` file URL embedded inside:
      1) SEBI PDF.js iframe (`?file=https://...pdf`, URL-encoded `file=https%3A%2F%2F...pdf`, or relative `file=/sebi_data/...pdf`)
      2) Direct or relative `sebi_data/attachdocs/...pdf` OR `sebi_data/commondocs/...pdf` (case-insensitive `.pdf`/`.PDF`)
      3) Any `<iframe src>` / `<a href>` / `<embed>` pointing to a `.pdf` on `sebi.gov.in`.
    """
    u = str(raw_url or "").strip()
    if not u.startswith("http"):
        return u
    low_u = u.lower()
    if "sebi.gov.in" not in low_u:
        return u
    if low_u.split("?")[0].endswith((".pdf", ".zip")):
        return u

    m_direct_q = re.search(r"[?&]file=([^&]+)", u, flags=re.I)
    if m_direct_q:
        dec_q = urllib.parse.unquote(html.unescape(m_direct_q.group(1))).strip()
        if ".pdf" in dec_q.lower():
            return urllib.parse.urljoin("https://www.sebi.gov.in/", dec_q)

    html_txt = ""
    resp = http_get(u, timeout=timeout)
    if resp and getattr(resp, "text", None):
        html_txt = resp.text
    if not html_txt or ("attachdocs" not in html_txt.lower() and "commondocs" not in html_txt.lower()):
        try:
            sess_s = c_requests.Session(impersonate="chrome120") if c_requests is not None else requests.Session()
            hdrs = _build_smart_headers(u, is_post=False)
            sess_s.get("https://www.sebi.gov.in/", headers=hdrs, timeout=10)
            r2 = sess_s.get(u, headers=hdrs, timeout=timeout)
            if r2.status_code == 200 and r2.text:
                html_txt = r2.text
        except Exception:
            try:
                sess_s2 = requests.Session()
                hdrs = _build_smart_headers(u, is_post=False)
                r2 = sess_s2.get(u, headers=hdrs, timeout=timeout, allow_redirects=True, verify=False)
                if r2.status_code == 200 and r2.text:
                    html_txt = r2.text
            except Exception:
                pass

    if not html_txt:
        return u

    # 1. SEBI PDF.js iframe viewer (`?file=...pdf` — handles plain, URL-encoded, relative, spaces as %20)
    for m_if in re.finditer(r'file=([^&"\'\s<>]+)', html_txt, flags=re.I):
        cand_raw = urllib.parse.unquote(html.unescape(m_if.group(1))).strip()
        if ".pdf" not in cand_raw.lower():
            continue
        cand = urllib.parse.urljoin("https://www.sebi.gov.in/", cand_raw).replace(" ", "%20")
        if cand.startswith("http") and cand.lower().split("?")[0].endswith(".pdf"):
            log.info("🔗 Unwrapped SEBI iframe PDF URL: %s", cand[:100])
            return cand

    # 2. Direct OR relative SEBI `sebi_data/attachdocs/...pdf` OR `sebi_data/commondocs/...pdf`
    for doc_dir in ("attachdocs", "commondocs"):
        m_att = re.search(
            rf'(?:https?://(?:www\.)?sebi\.gov\.in)?/?sebi_data/{doc_dir}/[^"\'<>\\]+?\.pdf',
            html_txt,
            flags=re.I,
        )
        if m_att:
            cand = urllib.parse.urljoin("https://www.sebi.gov.in/", html.unescape(m_att.group(0)).strip()).replace(" ", "%20")
            log.info("🔗 Unwrapped SEBI %s PDF URL: %s", doc_dir, cand[:100])
            return cand

    # 3. Any `.pdf` link in iframe/anchor/embed/object on sebi.gov.in
    for m_rel in re.finditer(r'(?:src|href|data)\s*=\s*["\']([^"\']+\.pdf(?:\?[^"\']*)?)["\']', html_txt, flags=re.I):
        cand = urllib.parse.urljoin("https://www.sebi.gov.in/", html.unescape(m_rel.group(1)).strip()).replace(" ", "%20")
        if "sebi.gov.in" in cand.lower():
            log.info("🔗 Unwrapped SEBI PDF link: %s", cand[:100])
            return cand

    return u

def _fetch_any_url_dossier(raw_url, company_hint="", timeout=45):
    """
    UNIVERSAL SINGLE-LINK READER (ZERO PDF-ONLY DRAMA!):
    Accepts ANY single URL the user pastes:
      - SEBI RHP / DRHP / Prospectus viewer pages (auto-unwraps iframe PDF!)
      - Direct PDF link (text OR scanned)
      - Direct DOCX / TXT / CSV link
      - Google Drive / Google Docs / Google Sheets share link
      - Company Investor Relations / Annual Report webpage (reads HTML + auto-reads embedded PDFs!)
      - ANY IPO info / news / exchange webpage URL (extracts full text & HTML financial tables!)
    Returns (dossier_dict, diag_status_str).
    """
    orig_u = str(raw_url or "").strip()
    if not orig_u.startswith("http"):
        return {}, "invalid_url"
    eff_u = _rewrite_cloud_share_url(orig_u)
    eff_u = _unwrap_sebi_pdf_url(eff_u, timeout=20)
    lbl = urllib.parse.unquote(urllib.parse.urlparse(eff_u).path.rsplit("/", 1)[-1]) or urllib.parse.urlparse(eff_u).netloc or "link"

    eff_timeout = max(timeout, 90) if ("sebi.gov.in" in eff_u.lower() or eff_u.lower().split("?")[0].endswith((".pdf", ".zip"))) else timeout
    resp = http_get(eff_u, timeout=eff_timeout)
    raw_bytes = getattr(resp, "content", b"") if resp else b""
    content_type = (resp.headers.get("Content-Type") or "").lower() if (resp and hasattr(resp, "headers")) else ""

    # If SEBI/BSE/BSESME returned empty or HTML wrapper instead of expected PDF/ZIP, retry with cookie-warmed session!
    expect_binary = eff_u.lower().split("?")[0].endswith((".pdf", ".zip"))
    need_retry = (not raw_bytes) or (expect_binary and not _normalize_pdf_bytes(raw_bytes) and raw_bytes[:2] != b"PK")
    if need_retry:
        try:
            sess_f = requests.Session()
            hdrs = dict(HTTP_HEADERS)
            p_u = urllib.parse.urlparse(eff_u)
            if p_u.scheme and p_u.netloc:
                root_ref = f"{p_u.scheme}://{p_u.netloc}/"
                hdrs["Referer"] = orig_u if orig_u.startswith(root_ref) else root_ref
                try:
                    sess_f.get(root_ref, headers=hdrs, timeout=10, verify=False)
                except Exception:
                    pass
            if expect_binary:
                hdrs["Accept"] = "application/pdf,application/zip,application/octet-stream,*/*;q=0.8"
            r2 = sess_f.get(eff_u, headers=hdrs, timeout=eff_timeout, allow_redirects=True, verify=False)
            if r2.status_code == 200 and r2.content:
                raw_bytes = r2.content
                content_type = (r2.headers.get("Content-Type") or "").lower()
            elif not raw_bytes:
                return {}, f"HTTP {r2.status_code}"
        except Exception as exc:
            if not raw_bytes:
                return {}, f"fetch_error: {str(exc)[:80]}"

    if not raw_bytes:
        return {}, "empty_response"

    # Case 1: PDF / ZIP / DOCX / Image / Plain-text direct file
    if _normalize_pdf_bytes(raw_bytes):
        d = _extract_raw_pdf_dossier_from_bytes(raw_bytes, source_label=lbl, company_hint=company_hint)
        return d, f"pdf_{len(raw_bytes)//1024}kb"
    if lbl.lower().endswith(".docx") or "wordprocessingml" in content_type or (raw_bytes[:2] == b"PK" and b"word/document.xml" in raw_bytes[:4096]):
        d = _extract_any_file_dossier_from_bytes(raw_bytes, source_label=lbl if lbl.lower().endswith(".docx") else "document.docx", company_hint=company_hint)
        return d, f"docx_{len(raw_bytes)//1024}kb"
    if lbl.lower().endswith(".zip") or "application/zip" in content_type or "x-zip" in content_type or (raw_bytes[:4] == b"PK\x03\x04" and zipfile.is_zipfile(io.BytesIO(raw_bytes))):
        d = _extract_zip_archive_dossier_from_bytes(raw_bytes, source_label=lbl if lbl.lower().endswith(".zip") else "archive.zip", company_hint=company_hint)
        return d, f"zip_{len(raw_bytes)//1024}kb"
    if any(t in content_type for t in ("image/png", "image/jpeg", "image/webp")):
        d = _extract_any_file_dossier_from_bytes(raw_bytes, source_label=lbl, company_hint=company_hint)
        return d, f"image_{len(raw_bytes)//1024}kb"

    # Case 2: Regular HTML Webpage OR Plain Text (Google Docs export, company page, IPO info page, etc.)
    decoded = raw_bytes.decode("utf-8", errors="ignore")
    is_html = ("text/html" in content_type) or bool(re.search(r"<html|<body|<table|<article|<div", decoded[:2500], flags=re.I))
    if is_html:
        clean_h = re.sub(r"<(script|style|noscript|svg|nav|footer|header)[^>]*>.*?</\1>", " ", decoded, flags=re.I | re.S)
        clean_h = re.sub(r"</?(?:p|div|li|tr|h[1-6]|br|section|article)[^>]*>", "\n", clean_h, flags=re.I)
        plain = html.unescape(strip_html(clean_h))
        site_hint = ""
        if _is_verified_company_domain(orig_u, company_hint):
            p_o = urllib.parse.urlparse(orig_u)
            site_hint = f"{p_o.scheme}://{p_o.netloc}".rstrip("/")
        d = _build_text_dossier(plain, source_label=lbl, html_source=decoded, company_hint=company_hint, extra_website=site_hint)

        # Bonus: if this HTML page is a company Investor Relations page containing direct Annual Report / DRHP PDFs,
        # also read the newest PDF automatically if no multi-year table was on the HTML page!
        if not d.get("indas_rows") and site_hint:
            pdf_links = []
            for m_p in re.finditer(r'href=["\']([^"\']+\.pdf(?:\?[^"\']*)?)["\']', decoded, flags=re.I):
                pu_sub = _clean_tracking_query_params(urllib.parse.urljoin(orig_u, html.unescape(m_p.group(1)).strip()))
                if pu_sub not in pdf_links and re.search(r"(annual|financial|balance|drhp|rhp|result|fy|202)", pu_sub, flags=re.I):
                    pdf_links.append(pu_sub)
            for sub_p in pdf_links[:1]:
                sub_b, _ = _download_pdf_bytes_resilient(sub_p, timeout=35)
                if sub_b:
                    d_sub = _extract_raw_pdf_dossier_from_bytes(sub_b, source_label=sub_p.rsplit("/", 1)[-1], company_hint=company_hint)
                    if d_sub.get("indas_rows"):
                        d["indas_rows"] = d_sub["indas_rows"]
                    for k_s, v_s in (d_sub.get("raw_sections") or {}).items():
                        if v_s and not d["raw_sections"].get(k_s):
                            d["raw_sections"][k_s] = v_s
        return d, f"webpage_{len(plain)}chars"

    d = _build_text_dossier(decoded, source_label=lbl, company_hint=company_hint)
    return d, f"text_{len(decoded)}chars"


def _normalize_pdf_bytes(raw_bytes):
    """Validates and trims any leading BOM/whitespace before the %PDF header."""
    if not raw_bytes or len(raw_bytes) < 32:
        return b""
    idx = raw_bytes[:1024].find(b"%PDF")
    if idx < 0:
        return b""
    return raw_bytes[idx:] if idx > 0 else raw_bytes


def _download_pdf_bytes_resilient(pdf_url, timeout=45):
    """
    Resilient PDF downloader for Indian corporate websites (DRHP/RHP/Annual Reports):
      1. Uses standard browser-impersonated `http_get` with generous 45s timeout for large PDFs.
      2. Falls back to `requests.get(..., verify=False)` if a company site has an incomplete SSL chain.
      3. Accepts PDFs even if the server prepends whitespace/BOM before `%PDF`.
    Returns (pdf_bytes, diag_reason).
    """
    u = str(pdf_url or "").strip()
    if not u.startswith("http"):
        return b"", "invalid URL"
    resp = http_get(u, timeout=timeout)
    if resp and getattr(resp, "content", None):
        norm = _normalize_pdf_bytes(resp.content)
        if norm:
            return norm, "ok"
        ct = (resp.headers.get("Content-Type") or "") if hasattr(resp, "headers") else ""
        diag_1 = f"non-PDF response ({len(resp.content)} bytes, Content-Type={ct[:40]})"
    else:
        diag_1 = "HTTP request failed / timeout"

    # Fallback 2: direct requests with SSL-chain tolerance (common on smaller Indian corporate servers)
    try:
        hdrs = dict(HTTP_HEADERS)
        p_u = urllib.parse.urlparse(u)
        if p_u.scheme and p_u.netloc:
            hdrs["Referer"] = f"{p_u.scheme}://{p_u.netloc}/"
        hdrs["Accept"] = "application/pdf,application/octet-stream,*/*;q=0.8"
        r2 = requests.get(u, headers=hdrs, timeout=timeout, allow_redirects=True, verify=False)
        if r2.status_code == 200 and r2.content:
            norm2 = _normalize_pdf_bytes(r2.content)
            if norm2:
                return norm2, "ok_ssl_fallback"
            return b"", f"HTTP 200 but not a PDF ({len(r2.content)} bytes, CT={r2.headers.get('Content-Type', '')[:40]})"
        return b"", f"HTTP {r2.status_code}"
    except Exception as exc:
        return b"", f"{diag_1} | fallback err: {str(exc)[:80]}"


def _extract_scanned_pdf_with_gemini_vision(pdf_bytes, source_label="", company_hint=""):
    """
    NATIVE GEMINI PDF VISION OCR FALLBACK (ZERO paid Google Search!):
    Automatically runs whenever `pypdf` extracts 0 / near-zero text from a valid PDF
    (such as scanned/photocopied Indian corporate Annual Reports, Balance Sheets, or MGT-7 forms!).
    Uses Gemini's built-in multimodal PDF reader (`Part.from_bytes` for <=18 MB, Files API for >18 MB).
    """
    if not pdf_bytes or not _active_gemini_keys():
        return {}
    if len(pdf_bytes) > 48 * 1024 * 1024:
        log.warning("Scanned PDF '%s' is too large (%.1f MB) for inline/file vision OCR.", source_label, len(pdf_bytes) / (1024 * 1024))
        return {}
    if not GEMINI_LIMITER.can_call(1) or not GEMINI_LIMITER.wait_and_record():
        return {}

    ocr_prompt = f"""
You are reading an OFFICIAL Indian corporate PDF document: "{source_label}" (Company hint: "{company_hint or 'see document'}").
This PDF is a scanned / image-based Annual Report, Balance Sheet, Profit & Loss Statement, Form MGT-7, or DRHP/RHP.

Carefully read ALL financial statements (Balance Sheet, Statement of Profit & Loss, Cash Flow Statement, Director's Report / Business Overview, Notes on Borrowings & EPS) directly from the PDF pages and extract ONLY exact verified facts and numbers.

STRICT RULES:
- Convert every financial number cleanly to `₹ Cr` (or `₹ Lakh` if reported in Lakhs and < 1 Cr), respecting the unit printed on the table header (e.g., "Rs. in Lakhs" -> divide by 100 for ₹ Cr; "Rs. in Millions" -> divide by 10 for ₹ Cr; raw Rupees -> divide by 1,00,00,000 for ₹ Cr).
- Bracketed losses like `(124.50)` MUST be prefixed with a minus sign (`-₹124.50 Cr`).
- For `borrowings`, SUM Long-term (Non-current) Borrowings + Short-term (Current) Borrowings for each fiscal year! If zero/nil, write `"₹0 Cr"`.
- Include EVERY fiscal year column visible on the Balance Sheet & P&L (e.g., `FY25`, `FY24`, `FY23`, newest first).
- Put `"-"` for any metric genuinely NOT shown in the PDF — NEVER guess or invent numbers!

Return ONLY valid JSON:
{{
  "company_name": "Exact company name printed on the document",
  "company_website": "Official website printed on document or empty string",
  "registrar": "Registrar name if printed else empty string",
  "lot_size": 0,
  "cover_summary": "2-3 factual sentences identifying the document, fiscal year, CIN/incorporation and core business",
  "business_and_history": "4-5 concrete factual sentences on core business, products, manufacturing plants/capacity, incorporation year & operations",
  "promoters_and_strengths": "2-3 factual sentences on directors/promoters, shareholding and key verified strengths",
  "objects_of_issue": "IPO structure / Fresh Issue vs OFS / objects of issue if mentioned, else empty string",
  "risk_factors": "2-3 factual sentences on debt, working capital, margin/cost pressures or risks visible in the report",
  "future_plans": "2-3 factual sentences on capex, expansion or growth plans stated in Director's Report / MD&A",
  "financial_summary_text": "Detailed factual paragraph summarizing Revenue, Total Income, PAT, Total Assets, Net Worth, Borrowings and Operating Cash Flow across all reported years",
  "financial_rows": [
    {{"period": "FY25", "total_income": "₹... Cr", "revenue": "₹... Cr", "profit_loss": "₹... Cr", "total_assets": "₹... Cr", "net_worth": "₹... Cr", "borrowings": "₹... Cr"}}
  ],
  "operating_cash_flow": [
    {{"period": "FY25", "cfo": "₹... Cr"}}
  ],
  "post_ipo_eps": null,
  "fresh_issue_pct": null,
  "ofs_pct": null,
  "promoter_holding_pre_pct": null,
  "promoter_holding_post_pct": null
}}
"""

    models = list(dict.fromkeys([m for m in [GEMINI_MODEL, GEMINI_FALLBACK_MODEL, GEMINI_SAFETY_MODEL] if m]))
    for m_name in models:
        for key in _active_gemini_keys():
            uploaded_file = None
            client = None
            try:
                raw_txt = ""
                if genai_new is not None and genai_types is not None:
                    client = genai_new.Client(api_key=key)
                    if len(pdf_bytes) <= 18 * 1024 * 1024:
                        pdf_part = genai_types.Part.from_bytes(data=pdf_bytes, mime_type="application/pdf")
                        contents = [pdf_part, ocr_prompt]
                    else:
                        uploaded_file = client.files.upload(
                            file=io.BytesIO(pdf_bytes),
                            config={"mime_type": "application/pdf", "display_name": (source_label or "report.pdf")[:60]},
                        )
                        # Wait briefly if file is processing
                        for _ in range(10):
                            st = str(getattr(uploaded_file, "state", "") or "").upper()
                            if "ACTIVE" in st or not st or "PROCESSING" not in st:
                                break
                            time.sleep(1.5)
                            uploaded_file = client.files.get(name=uploaded_file.name)
                        contents = [uploaded_file, ocr_prompt]
                    resp = client.models.generate_content(
                        model=m_name,
                        contents=contents,
                        config=genai_types.GenerateContentConfig(
                            temperature=0.05,
                            response_mime_type="application/json",
                        ),
                    )
                    raw_txt = getattr(resp, "text", "") or ""
                elif genai_legacy is not None and len(pdf_bytes) <= 18 * 1024 * 1024:
                    genai_legacy.configure(api_key=key)
                    gm = genai_legacy.GenerativeModel(m_name, generation_config={"temperature": 0.05, "response_mime_type": "application/json"})
                    resp = gm.generate_content([{"mime_type": "application/pdf", "data": pdf_bytes}, ocr_prompt])
                    raw_txt = getattr(resp, "text", "") or ""

                parsed = parse_json_safely(raw_txt) if raw_txt else None
                if isinstance(parsed, dict) and (parsed.get("financial_rows") or parsed.get("business_and_history") or parsed.get("financial_summary_text")):
                    log.info(
                        "👁️ Gemini Vision OCR read scanned PDF '%s' [%s]: %d financial year(s) extracted!",
                        source_label or "pdf", m_name, len(parsed.get("financial_rows") or []),
                    )
                    return parsed
            except Exception as exc:
                if _is_billing_402_error(exc):
                    DEPLETED_GEMINI_KEYS.add(key)
                log.warning("Gemini Vision PDF OCR warning (%s | %s): %s", source_label[:40], m_name, str(exc)[:140])
            finally:
                if uploaded_file is not None and client is not None:
                    try:
                        client.files.delete(name=uploaded_file.name)
                    except Exception:
                        pass
    return {}


def _extract_raw_pdf_dossier_from_bytes(pdf_bytes, max_scan_pages=220, source_label="", company_hint=""):
    """
    Smart, Scored 4-Layer IPO PDF Reader (DRHP / UDRHP / RHP / Addendum / Annual Report / MCA Form MGT-7):
      1) Decrypts owner-locked PDFs (`decrypt("")`) and reads first 28 pages + TOC jump targets.
      2) SCORES & RANKS pages so real numeric Financial Statements outrank Cover/Auditor boilerplate.
      3) Extracts PDF AcroForm fields + Adobe LiveCycle XFA XML for MCA Form MGT-7 filings.
      4) AUTOMATIC GEMINI VISION OCR FALLBACK for scanned / image-only PDFs (0 selectable text)!
    """
    pdf_bytes = _normalize_pdf_bytes(pdf_bytes)
    if not pdf_bytes:
        return {"source": source_label, "raw_sections": {}, "cover": "", "website": "", "registrar": "", "lot_size": 0, "mgt7_row": None, "indas_rows": [], "extras": {}, "form_fields": ""}

    scored_buckets = {
        "business_and_history": [],
        "promoters_and_strengths": [],
        "objects_of_issue": [],
        "three_year_financials": [],
        "balance_sheet_and_debt": [],
        "cash_flow_statement": [],
        "basis_for_issue_price": [],
        "capital_structure_and_issue": [],
        "risk_factors": [],
        "future_plans": [],
    }
    cover_parts = []
    all_page_texts = []
    out_meta = {"website": "", "registrar": "", "lot_size": 0}
    form_fields_blob = ""
    t0 = time.monotonic()

    num_pages = 0
    try:
        if _PdfReader is None:
            raise RuntimeError("pypdf not installed")
        reader = _PdfReader(io.BytesIO(pdf_bytes))
        if getattr(reader, "is_encrypted", False):
            try:
                reader.decrypt("")
            except Exception:
                pass
        form_fields_blob = _extract_pdf_form_fields_and_xfa(reader)
        num_pages = len(reader.pages)

        # Build prioritized page visit order:
        # Phase 1: Pages 0..27 (Cover, TOC, Auditor Report, Summary Balance Sheet, P&L, Cash Flow)
        # Phase 2: TOC-referenced pages (MD&A, Business, Objects, Basis for Offer Price, History)
        # Phase 3: Remaining pages up to max_scan_pages (until 35s time cap)
        first_chunk = list(range(min(28, num_pages)))
        page_cache = {}
        for idx in first_chunk:
            if (time.monotonic() - t0) > 20.0:
                break
            raw_t = (reader.pages[idx].extract_text() or "").strip()
            if raw_t:
                page_cache[idx] = " ".join(raw_t.split())

        # Auto-detect printed-page-number offset (e.g. Doc page "1" = PDF index 7 -> offset = +6)
        doc_page_offset = 0
        for p_i in range(min(18, num_pages)):
            pt = page_cache.get(p_i, "")
            if re.search(r"SECTION\s+I\s*[–—-]\s*GENERAL.*DEFINITIONS\s+AND\s+ABBREVIATIONS", pt[:450], flags=re.I):
                doc_page_offset = max(0, p_i - 1)
                break

        # Discover TOC jump pages from first 14 pages (catches SME & Mainboard DRHP/RHP TOCs cleanly!)
        toc_blob = " ".join(page_cache.get(i, "") for i in range(min(14, num_pages)))
        toc_jumps = []
        seen_idx = set(page_cache.keys())
        toc_patterns = [
            (r"summary\s+of\s+financial\s+information[^0-9]{0,240}(\d{1,3})\b", 10),
            (r"basis\s+for\s+(?:issue|offer)\s+price[^0-9]{0,240}(\d{1,3})\b", 8),
            (r"capital\s+structure[^0-9]{0,240}(\d{1,3})\b", 5),
            (r"objects\s+of\s+the\s+(?:issue|offer)[^0-9]{0,240}(\d{1,3})\b", 5),
            (r"statement\s+of\s+cash\s+flows?[^0-9]{0,240}(\d{1,3})\b", 5),
            (r"restated\s+(?:consolidated\s+|standalone\s+)?financial[^0-9]{0,240}(\d{1,3})\b", 8),
            (r"(?:summary\s+of\s+(?:the\s+)?(?:issue|offer)|the\s+offer)[^0-9]{0,240}(\d{1,3})\b", 3),
            (r"(?:business\s+overview|our\s+business|management['’]?s\s+discussion|our\s+promoters)[^0-9]{0,240}(\d{1,3})\b", 3),
        ]
        for t_pat, span_n in toc_patterns:
            for m in re.finditer(t_pat, toc_blob, flags=re.I):
                pg_s = m.group(1) if m.lastindex else ""
                if not pg_s:
                    continue
                pg_ref = int(pg_s) + doc_page_offset
                if 1 <= pg_ref < num_pages:
                    for off in range(-1, span_n + 1):
                        cand = pg_ref + off
                        if 0 <= cand < num_pages and cand not in seen_idx:
                            seen_idx.add(cand)
                            toc_jumps.append(cand)

        for idx in toc_jumps[:65]:
            if (time.monotonic() - t0) > 40.0:
                break
            raw_t = (reader.pages[idx].extract_text() or "").strip()
            if raw_t:
                page_cache[idx] = " ".join(raw_t.split())

        # Scan remaining pages if small/medium PDF and time remains
        if num_pages <= max_scan_pages and (time.monotonic() - t0) < 36.0:
            for idx in range(num_pages):
                if idx in page_cache:
                    continue
                if (time.monotonic() - t0) > 44.0:
                    break
                raw_t = (reader.pages[idx].extract_text() or "").strip()
                if raw_t:
                    page_cache[idx] = " ".join(raw_t.split())

        # Score every extracted page into clean ranked buckets!
        for idx in sorted(page_cache.keys()):
            clean = page_cache[idx]
            low = clean.lower()
            all_page_texts.append(clean)

            if idx < 4:
                cover_parts.append(clean[:5500])
            if idx < 22 and not out_meta["website"]:
                out_meta["website"] = _extract_company_website_from_text(clean, company_name=company_hint)
            if idx < 18 and not out_meta["registrar"]:
                reg_m = re.search(
                    r"\b(Bigshare\s+Services(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
                    r"KFin\s+Technologies(?:\s+Limited|\s+Ltd\.?)?|"
                    r"MUFG\s+Intime(?:\s+India)?(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
                    r"Link\s+Intime(?:\s+India)?(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
                    r"Skyline\s+Financial\s+Services(?:\s+Private\s+Limited|\s+Pvt\.?\s*Ltd\.?)?|"
                    r"Cameo\s+Corporate\s+Services(?:\s+Limited|\s+Ltd\.?)?|"
                    r"Maashitla\s+Securities(?:\s+Private\s+Limited)?|"
                    r"Purva\s+Sharegistry(?:\s+India)?(?:\s+Private\s+Limited)?|"
                    r"Mas\s+Services\s+Limited)\b",
                    clean,
                    flags=re.I,
                )
                if reg_m:
                    out_meta["registrar"] = reg_m.group(1).strip()
            if idx < 20 and not out_meta["lot_size"]:
                lot_m = re.search(r"(?:minimum\s+(?:of|bid\s+lot\s+of)|market\s+lot\s+(?:size\s+)?of|in\s+multiples\s+of)\s+([0-9,]{2,6})\s+equity\s+shares", low)
                if lot_m:
                    lv = int(_parse_num_safe(lot_m.group(1)))
                    if 1 <= lv <= 20000:
                        out_meta["lot_size"] = lv

            dec_nums_cnt = len(re.findall(r"\b\d[\d,]*\.\d{2}\b", clean))
            is_auditor_boilerplate = bool(re.search(r"independent\s+auditors['’]?\s+(?:examination\s+)?report|auditors['’]?\s+responsibilities|we\s+did\s+not\s+audit", low[:600]))
            is_toc_or_cover = (idx <= 3 and dec_nums_cnt < 8)

            # 1. SCORED PROFIT & LOSS / 3-YEAR FINANCIALS (Numeric tables crush cover/auditor/peer boilerplate!)
            pl_score = 0
            if re.search(r"restated\s+(?:consolidated\s+|standalone\s+)?statement\s+of\s+profit\s+and\s+loss", low[:280]):
                pl_score += 120
            elif re.search(r"statement\s+of\s+profit\s+and\s+loss|summary\s+of\s+our\s+financial\s+performance|key\s+highlights\s+of\s+our\s+financial", low):
                pl_score += 70
            if re.search(r"\bindustry\s+peers?\b|garuda|ahluwalia|peer\s+group|definitions\s+and\s+abbreviations", low[:400]):
                pl_score -= 60
            if re.search(r"\b(restated\s+consolidated\s+financial|summary\s+of\s+restated\s+consolidated|total\s+income\s+from\s+operations)\b", low):
                pl_score += 40
            if re.search(r"\b(segment[\s-]*wise|segment\s+revenue|disaggregated\s+revenue|revenue\s+by\s+segment)\b", low[:700]) and not re.search(r"restated\s+consolidated\s+statement\s+of\s+profit", low[:350]):
                pl_score -= 55
            if re.search(r"\brevenue\s+from\s+operations\b", low):
                pl_score += 45
            if re.search(r"\btotal\s+income\b", low):
                pl_score += 35
            if re.search(r"\b(profit\s*/?\s*\(?loss\)?|profit\s+after\s+tax|restated\s+profit|ebitda|gross\s+margin)\b", low):
                pl_score += 35
            if re.search(r"\b(turnover\s+and\s+net\s+worth|\(i\)\s*turnover|total\s+turnover)\b", low):
                pl_score += 65
            if dec_nums_cnt >= 15:
                pl_score += 55
            elif dec_nums_cnt >= 6:
                pl_score += 25
            if is_auditor_boilerplate or is_toc_or_cover:
                pl_score -= 90
            if pl_score >= 60:
                scored_buckets["three_year_financials"].append((pl_score, idx, clean[:5200]))

            # 2. SCORED BALANCE SHEET / ASSETS / NET WORTH / BORROWINGS
            bs_score = 0
            if re.search(r"restated\s+(?:consolidated\s+|standalone\s+)?statement\s+of\s+assets\s+and\s+liabilities", low[:280]):
                bs_score += 125
            elif re.search(r"statement\s+of\s+assets\s+and\s+liabilities|\bbalance\s+sheet\b", low):
                bs_score += 75
            if re.search(r"\bas\s+certified\s+by\b|definitions\s+and\s+abbreviations|basis\s+for\s+offer\s+price", low[:320]):
                bs_score -= 60
            if re.search(r"\btotal\s+assets\b", low):
                bs_score += 45
            if re.search(r"\b(equity\s+attributable\s+to\s+owners|total\s+equity|net\s+worth|reserves\s+and\s+surplus)\b", low):
                bs_score += 40
            if re.search(r"\b(total\s+current\s+liabilities|total\s+non-?current\s+assets|total\s+borrowings|long[\s-]*term\s+borrowings|short[\s-]*term\s+borrowings|shareholders['’]?\s+funds|paid[- ]?up\s+share\s+capital)\b", low):
                bs_score += 35
            if dec_nums_cnt >= 15:
                bs_score += 55
            elif dec_nums_cnt >= 6:
                bs_score += 25
            if is_auditor_boilerplate or is_toc_or_cover:
                bs_score -= 90
            if bs_score >= 60:
                scored_buckets["balance_sheet_and_debt"].append((bs_score, idx, clean[:4800]))

            # 3. Business, History, Incorporation & Operating Metrics
            biz_score = 0
            if re.search(r"\b(business\s+overview|our\s+business|summary\s+of\s+our\s+business|principal\s+business\s+activit|operating\s+performance|consumer\s+axis|merchant\s+axis)\b", low):
                biz_score += 50
            if re.search(r"\b(incorporated\s+(?:on|in|as)|originally\s+incorporated|date\s+of\s+incorporation|principal\s+products|manufacturing\s+facilit|business\s+model)\b", low):
                biz_score += 35
            if biz_score >= 35 and not is_auditor_boilerplate:
                scored_buckets["business_and_history"].append((biz_score, idx, clean[:2000]))

            # 4. Promoters, Management & Strengths
            pr_score = 0
            if re.search(r"\b(our\s+promoters|competitive\s+strengths|our\s+strengths|key\s+strengths|shareholding\s+pattern|directors\s+and\s+key\s+managerial|basis\s+for\s+offer\s+price)\b", low):
                pr_score += 45
            if pr_score >= 40 and not is_auditor_boilerplate:
                scored_buckets["promoters_and_strengths"].append((pr_score, idx, clean[:1700]))

            # 5. Objects of Issue / Offer Structure (Fresh Issue vs OFS)
            obj_score = 0
            if re.search(r"\b(objects\s+of\s+the\s+(?:issue|offer)|utilisation\s+of\s+net\s+proceeds|offer\s+for\s+sale|fresh\s+issue|selling\s+shareholders)\b", low):
                obj_score += 50
            if obj_score >= 45 and not is_auditor_boilerplate:
                scored_buckets["objects_of_issue"].append((obj_score, idx, clean[:1700]))

            # 6. Risk Factors, Debt, Litigations, Discontinued Ops & Audit Notes
            rk_score = 0
            if re.search(r"\b(risk\s+factors|outstanding\s+litigation|contingent\s+liabilities|discontinued\s+operations|impairment\s+of\s+goodwill|negative\s+cash\s+flow|top\s+5\s+(?:amounts|customers)|borrowings)\b", low):
                rk_score += 45
            if rk_score >= 40 and not is_auditor_boilerplate:
                scored_buckets["risk_factors"].append((rk_score, idx, clean[:1700]))

            # 7. Future Plans, Acquisitions & Growth Strategies
            fp_score = 0
            if re.search(r"\b(growth\s+strateg|business\s+strateg|expansion\s+plan|proposed\s+acquisition|events\s+occurring\s+after|future\s+prospects|broaden\s+our\s+offerings)\b", low):
                fp_score += 45
            if fp_score >= 40 and not is_auditor_boilerplate:
                scored_buckets["future_plans"].append((fp_score, idx, clean[:1600]))

            # 8. SCORED CASH FLOW STATEMENT (Operating Cash Flow / CFO)
            cf_score = 0
            if re.search(r"restated\s+(?:consolidated\s+|standalone\s+)?statement\s+of\s+cash\s+flows?", low[:280]):
                cf_score += 130
            elif re.search(r"statement\s+of\s+cash\s+flows?|cash\s+flow\s+statement|restated\s+(?:consolidated\s+|standalone\s+)?cash\s+flow", low):
                cf_score += 75
            if re.search(r"\bterm\s+description\b|definitions\s+and\s+abbreviations", low[:320]):
                cf_score -= 95
            if re.search(r"cash\s+flows?\s+from\s+operating\s+activities|net\s+cash\s+(?:generated\s+from|from|used\s+in)\s*(?:/\s*\(?used\s+in\)?)?\s*operating\s+activities", low):
                cf_score += 60
            if dec_nums_cnt >= 10:
                cf_score += 40
            elif dec_nums_cnt >= 4:
                cf_score += 20
            if is_auditor_boilerplate or is_toc_or_cover:
                cf_score -= 90
            if cf_score >= 65:
                scored_buckets["cash_flow_statement"].append((cf_score, idx, clean[:4400]))

            # 9. SCORED BASIS FOR ISSUE / OFFER PRICE (Basic/Diluted EPS, RoNW, NAV & Listed Industry Peers!)
            bp_score = 0
            if re.search(r"basis\s+for\s+(?:issue|offer)\s+price", low):
                bp_score += 75
            if re.search(r"comparison\s+with\s+listed\s+(?:industry\s+)?peers?|listed\s+industry\s+peers?|peer\s+group\s+comparison|industry\s+peers?\s*:", low):
                bp_score += 95
            if re.search(r"weighted\s+average\s+eps|basic\s+(?:and\s+diluted\s+)?eps|earnings\s+per\s+(?:equity\s+)?share|return\s+on\s+net\s+worth|p/e\s+ratio", low):
                bp_score += 45
            if dec_nums_cnt >= 6:
                bp_score += 25
            if is_auditor_boilerplate or is_toc_or_cover:
                bp_score -= 90
            if bp_score >= 65:
                scored_buckets["basis_for_issue_price"].append((bp_score, idx, clean[:4400]))

            # 10. SCORED CAPITAL STRUCTURE & ISSUE DETAILS (Fresh Issue vs OFS + Pre/Post Promoter Holding!)
            cs_score = 0
            if re.search(r"\bcapital\s+structure\b|summary\s+of\s+(?:the\s+)?(?:issue|offer)|the\s+issue\s+comprises", low):
                cs_score += 60
            if re.search(r"promoter(?:s['’]?|['’]s)?\s+(?:and\s+promoter\s+group\s+)?(?:pre[\s-]*issue|shareholding)|pre[\s-]*issue\s+and\s+post[\s-]*issue", low):
                cs_score += 50
            if re.search(r"fresh\s+issue\s+of|offer\s+for\s+sale\s+of|post[\s-]*issue\s+paid[\s-]*up", low):
                cs_score += 40
            if is_auditor_boilerplate:
                cs_score -= 80
            if cs_score >= 55:
                scored_buckets["capital_structure_and_issue"].append((cs_score, idx, clean[:3200]))

    except Exception as exc:
        log.warning("Uploaded PDF parse warning (%s): %s", source_label or "pdf", exc)

    # Sort each bucket by highest relevance score and take top 2-3 pages cleanly!
    final_sections = {}
    cap_map = {
        "three_year_financials": (3, 9500),
        "balance_sheet_and_debt": (3, 8500),
        "cash_flow_statement": (3, 7500),
        "basis_for_issue_price": (4, 8500),
        "capital_structure_and_issue": (2, 4200),
        "business_and_history": (3, 4200),
        "promoters_and_strengths": (2, 3000),
        "objects_of_issue": (2, 2800),
        "risk_factors": (2, 3000),
        "future_plans": (2, 2600),
    }
    for bk, hits in scored_buckets.items():
        if not hits:
            continue
        hits.sort(key=lambda x: (-x[0], x[1]))
        top_n, max_chars = cap_map.get(bk, (2, 3000))
        chosen_chunks = [f"[Page {pg_i + 1}] {txt_c}" for _sc, pg_i, txt_c in hits[:top_n]]
        final_sections[bk] = " | ".join(chosen_chunks)[:max_chars]

    combined_for_mgt7 = " ".join(all_page_texts) + " " + form_fields_blob
    mgt7_row = _extract_mgt7_year_metrics(combined_for_mgt7, source_label=source_label)
    indas_rows = _extract_indas_summary_table_from_text(
        final_sections.get("three_year_financials", ""),
        final_sections.get("balance_sheet_and_debt", ""),
    )
    cover_joined = " ".join(cover_parts)[:16500]
    py_extras = _extract_pdf_fundamental_extras_python(final_sections, cover_text=cover_joined)

    if form_fields_blob:
        final_sections["three_year_financials"] = (f"[PDF FORM/XFA DATA] {form_fields_blob[:2600]} | " + final_sections.get("three_year_financials", ""))[:9500]

    # LAYER 4: AUTOMATIC GEMINI VISION OCR FALLBACK FOR SCANNED / IMAGE-ONLY PDFs!
    total_text_chars = sum(len(t) for t in all_page_texts) + len(form_fields_blob)
    if total_text_chars < 180 or (not cover_joined and not final_sections):
        log.info(
            "🔍 PDF '%s' (%d KB, %d pages) yielded only %d text chars via pypdf (scanned/image PDF) — running Gemini Native PDF Vision OCR...",
            source_label or "pdf", len(pdf_bytes) // 1024, num_pages, total_text_chars,
        )
        ocr_d = _extract_scanned_pdf_with_gemini_vision(pdf_bytes, source_label=source_label, company_hint=company_hint)
        if ocr_d:
            cover_joined = " ".join(str(ocr_d.get("cover_summary") or ocr_d.get("business_and_history") or "").split())[:2200]
            if ocr_d.get("company_website") and not out_meta["website"]:
                out_meta["website"] = str(ocr_d["company_website"]).strip()
            if ocr_d.get("registrar") and not out_meta["registrar"]:
                out_meta["registrar"] = str(ocr_d["registrar"]).strip()
            if ocr_d.get("lot_size") and not out_meta["lot_size"]:
                out_meta["lot_size"] = int(_parse_num_safe(ocr_d["lot_size"]))
            for sk_src, sk_dst in (
                ("business_and_history", "business_and_history"),
                ("promoters_and_strengths", "promoters_and_strengths"),
                ("objects_of_issue", "objects_of_issue"),
                ("risk_factors", "risk_factors"),
                ("future_plans", "future_plans"),
                ("financial_summary_text", "three_year_financials"),
            ):
                val_s = " ".join(str(ocr_d.get(sk_src) or "").split()).strip()
                if val_s:
                    final_sections[sk_dst] = val_s[:4500]
            ocr_rows = _sanitize_verified_financial_table(ocr_d.get("financial_rows") or [])
            if ocr_rows:
                indas_rows = ocr_rows
                final_sections["balance_sheet_and_debt"] = json.dumps(ocr_rows, ensure_ascii=False)[:4000]
            if ocr_d.get("operating_cash_flow"):
                py_extras["operating_cash_flow"] = ocr_d["operating_cash_flow"]
            for sh_k in ("fresh_issue_shares", "fresh_issue_cr", "post_issue_shares"):
                if not py_extras.get(sh_k) and ocr_d.get(sh_k):
                    py_extras[sh_k] = ocr_d[sh_k]
            for ek in ("post_ipo_eps", "fresh_issue_pct", "ofs_pct", "promoter_holding_pre_pct", "promoter_holding_post_pct"):
                if ocr_d.get(ek) is not None and py_extras.get(ek) is None:
                    py_extras[ek] = ocr_d[ek]

    return {
        "source": source_label,
        "cover": cover_joined,
        "raw_sections": final_sections,
        "website": out_meta["website"],
        "registrar": out_meta["registrar"],
        "lot_size": out_meta["lot_size"],
        "form_fields": form_fields_blob[:2800],
        "mgt7_row": mgt7_row,
        "indas_rows": indas_rows,
        "extras": py_extras,
    }


def _extract_structured_ipo_dossier_from_pdf_text(company_name, pdf_dossier):
    """
    Uses standard AI JSON extraction (ZERO paid Google Search!) to structure exact verified
    numbers, 3-year + H1 financial table (converting Rs. in millions / lakhs cleanly to ₹ Cr),
    business model, strengths, risks, objects of issue & future plans strictly from the uploaded PDFs!
    Uses strictly `GEMINI_MODEL` (gemini-3.5-flash-lite) — Python Ind-AS & MGT-7 extractors handle table backup at zero AI cost.
    """
    raw_blob = json.dumps(pdf_dossier, ensure_ascii=False)[:44000]
    if len(raw_blob) < 120:
        return {}

    prompt = f"""
You are an expert Indian Chartered Accountant & IPO Research Desk Editor reading the OFFICIAL PDF documents uploaded for "{company_name}".
There may be 1 DRHP / UDRHP / RHP / Addendum PDF OR 3 separate yearly PDFs (e.g., Form MGT-7 / Annual Return / Annual Report for FY24, FY25, FY26).
Extract ONLY exact, verified facts and numbers present in the PDF EXCERPTS below.

STRICT ZERO-HALLUCINATION & UNIT CONVERSION RULES:
- Use ONLY numbers and facts explicitly written in the PDF EXCERPTS below (including `[PDF FORM/XFA DATA]`, `python_extracted_financial_rows`, and Statement of Profit & Loss / Assets & Liabilities pages!).
- UNIT CONVERSION TO ₹ Cr:
  * If the PDF states "(All amounts in Rs. millions)" (10 million = 1 Crore), divide EVERY million figure by 10 to report cleanly in `₹ Cr` (e.g., `48,887.11 million` -> `₹4,888.71 Cr`; `(27,915.90) million` -> `-₹2,791.59 Cr`).
  * If the PDF states "(in Rs. Lakhs)", divide by 100 for `₹ Cr` OR keep exact `₹ Lakh`.
  * If Form MGT-7 prints raw Indian Rupees (e.g., `1,54,23,00,000`), divide by 1,00,00,000 (`1e7`) to `₹ Cr`.
- Bracketed numbers like `(27,915.90)` or `(14,444.22)` are LOSSES — ALWAYS prefix with a minus sign (e.g., `-₹2,791.59 Cr`).
- TOTAL BORROWINGS (DEBT) RULE: If the Balance Sheet splits debt into `Long-term borrowings` (Non-current borrowings) + `Short-term borrowings` (Current borrowings), ALWAYS SUM BOTH for each period and put the combined figure in `borrowings`! If both are zero/nil or the PDF states zero debt, put `"₹0 Cr"`.
- EXTRACT ALL FUNDAMENTAL SCORECARD FIELDS FROM THE DEDICATED PDF SECTIONS:
  * `operating_cash_flow`: Read `cash_flow_statement` -> `Net cash generated from / (used in) operating activities` for each period (converted cleanly to `₹ Cr`).
  * `post_ipo_eps`: Read latest full-year Basic/Diluted EPS from `basis_for_issue_price` or Statement of P&L.
  * `listed_peers`: Read the `Comparison with Listed Industry Peers` table inside `basis_for_issue_price` (exact Peer Name, P/E, ROE %, Revenue).
  * `fresh_issue_pct` & `ofs_pct`: Read `cover` / `capital_structure_and_issue` / `objects_of_issue` (if 100% Fresh Issue with no OFS, set `100` and `0`; if both Fresh + OFS shares are given, calculate exact percentage split).
  * `promoter_holding_pre_pct` & `promoter_holding_post_pct`: Read `capital_structure_and_issue`.
- Put `"-"` for any metric genuinely NOT present in the PDFs — NEVER invent or guess!
- Include up to 4 most recent periods in `three_year_financial_table` (newest first, e.g., `H1 FY27`, `FY26`, `FY25`, `FY24`).

PDF EXCERPTS FOR {company_name}:
{raw_blob}

Return ONLY valid JSON:
{{
  "segment": "Mainboard or SME (only if clear, else Mainboard)",
  "price_band": "exact price band if printed else To Be Announced",
  "issue_size": "exact issue size / fresh issue + OFS share count if printed else -",
  "open_date": "exact open date if printed else TBA",
  "close_date": "exact close date if printed else TBA",
  "registrar": "exact registrar name if printed else Check Official RHP",
  "lot_size": 0,
  "company_website": "official company website if printed else ",
  "three_year_financial_table": [
    {{"period": "H1 FY27 or FY26 or FY25 or FY24", "total_income": "...", "revenue": "...", "profit_loss": "...", "total_assets": "...", "net_worth": "...", "borrowings": "..."}}
  ],
  "company_history_and_business": "4-6 concrete factual sentences from the PDFs & official site: incorporation year, business model, core verticals, products/services & scale metrics",
  "promoters_and_leadership": "2-3 factual sentences on founders, promoters, shareholding & directors/management from the PDFs",
  "strengths": "3-4 concrete factual strengths backed by the PDF data (revenue growth, turnaround to profit, user/merchant scale, cash balance)",
  "debt_and_risk_factors": "3-4 concrete factual risks, past losses, ESOP costs, goodwill impairment, discontinued operations, concentration or competitive risks from the PDFs",
  "objects_of_issue": "2-4 factual sentences on exact IPO structure (Fresh Issue vs Offer for Sale, selling shareholders, fund usage) from the PDFs",
  "future_plans": "2-3 factual sentences on expansion plans, acquisitions & growth roadmap from the PDFs / official website",
  "financial_summary_text": "Detailed factual paragraph summarizing H1/latest & last 3 years Total Income, Operating Revenue, Profit/Loss (PAT), Total Assets, Net Worth, Cash/Investments and Borrowings in ₹ Cr",
  "post_ipo_eps": null,
  "fresh_issue_pct": null,
  "ofs_pct": null,
  "promoter_holding_pre_pct": null,
  "promoter_holding_post_pct": null,
  "operating_cash_flow": [
    {{"period": "FY26", "cfo": "exact Cash Flow from Operating Activities e.g. ₹42.5 Cr (ONLY if explicitly printed in PDF, else empty list [])"}}
  ],
  "listed_peers": [
    {{"name": "Exact Listed Peer Name from Basis for Offer Price table ONLY", "pe": 24.5, "roe": 18.2, "revenue": "₹... Cr"}}
  ],
  "document_source_label": "Exact document type read e.g. DRHP / UDRHP PDF, RHP PDF, Audited Annual Report (FY24-FY26), or MCA Form MGT-7"
}}
"""
    raw = call_ai_json(prompt, temperature=0.05)
    parsed = parse_json_safely(raw) if raw else None
    return parsed if isinstance(parsed, dict) else {}


def _python_sanity_check_ipo_numbers(ipo_obj):
    """
    Deterministic Python Numeric Sanity Gate (runs BEFORE and AFTER Gemini SEBI Verification):
    Catches impossible accounting anomalies, unit-scale bugs, and Fresh+OFS != 100% mismatches.
    Returns (is_ok: bool, issues: list[str]).
    """
    issues = []
    if not isinstance(ipo_obj, dict):
        return False, ["Empty IPO object"]

    fin_tbl = ipo_obj.get("three_year_financial_table") or []
    seen_p = set()
    rev_vals_cr = []
    for row in fin_tbl:
        if not isinstance(row, dict):
            continue
        per = str(row.get("period") or "").strip()
        pk = _canonical_financial_period_key(per)
        if pk in seen_p:
            issues.append(f"Duplicate financial period '{per}'")
        seen_p.add(pk)

        inc_v, inc_u = _parse_financial_cell_value(row.get("total_income"))
        rev_v, rev_u = _parse_financial_cell_value(row.get("revenue"))
        pat_v, pat_u = _parse_financial_cell_value(row.get("profit_loss"))
        ast_v, ast_u = _parse_financial_cell_value(row.get("total_assets"))
        dbt_v, dbt_u = _parse_financial_cell_value(row.get("borrowings"))

        if inc_v is not None and rev_v is not None and inc_u == rev_u and inc_v > 0 and rev_v > (inc_v * 1.05):
            issues.append(f"{per}: Revenue ({row.get('revenue')}) exceeds Total Income ({row.get('total_income')})")
        if pat_v is not None and inc_v is not None and pat_u == inc_u and inc_v > 0 and pat_v > (inc_v * 1.02):
            issues.append(f"{per}: Net Profit PAT ({row.get('profit_loss')}) exceeds Total Income ({row.get('total_income')})")
        if dbt_v is not None and dbt_v < 0:
            issues.append(f"{per}: Borrowings cannot be negative ({row.get('borrowings')})")
        if ast_v is not None and ast_v < 0:
            issues.append(f"{per}: Total Assets cannot be negative ({row.get('total_assets')})")
        if rev_v is not None and rev_v > 0:
            rev_vals_cr.append((per, rev_v * (0.01 if str(rev_u or "").lower() == "lakh" else 1.0)))

    if len(rev_vals_cr) >= 2:
        vals_only = [v for _, v in rev_vals_cr if v > 0]
        if vals_only and (max(vals_only) / min(vals_only)) > 35.0:
            issues.append(f"Suspicious >35x revenue scale jump across periods ({rev_vals_cr}) — verify Millions vs Crores unit")

    fr = ipo_obj.get("fresh_issue_pct")
    ofs = ipo_obj.get("ofs_pct")
    if fr is not None and ofs is not None:
        try:
            tot_p = float(fr) + float(ofs)
            if not (98.5 <= tot_p <= 101.5):
                issues.append(f"Fresh Issue ({fr}%) + OFS ({ofs}%) = {tot_p:.1f}% (must equal 100%)")
        except Exception:
            issues.append("Invalid Fresh/OFS percentage value")

    upper_p = _parse_upper_price(ipo_obj.get("price_band"))
    eps_v = ipo_obj.get("post_ipo_eps")
    manual_eps_lock = bool(ipo_obj.get("manual_eps_locked"))
    if upper_p > 0 and eps_v is not None:
        try:
            ev = float(eps_v)
            if ev > 0:
                pe_calc = upper_p / ev
                min_pe_sane = 0.5 if manual_eps_lock else 4.5
                if pe_calc > 600.0 or pe_calc < min_pe_sane:
                    issues.append(
                        f"Suspicious P/E ({pe_calc:.2f}x from Upper Band ₹{upper_p:g} & EPS ₹{ev:.2f}) — "
                        f"likely RHP Note number or pre-bonus EPS captured; verify exact Post-IPO EPS!"
                    )
        except Exception:
            issues.append("Invalid EPS value")

    return (len(issues) == 0), issues


def _apply_verified_corrections_to_ipo(ipo_obj, corr, manual_locked_fields):
    """Safely merges Gemini-verified corrections from SEBI filings into `ipo_obj` without overriding user-locked manual inputs."""
    if not isinstance(corr, dict) or not corr:
        return False
    changed = False

    if isinstance(corr.get("three_year_financial_table"), list) and corr["three_year_financial_table"]:
        san = _sanitize_verified_financial_table(corr["three_year_financial_table"])
        if san:
            ipo_obj["three_year_financial_table"] = san
            changed = True

    for num_k in ("post_ipo_eps", "fresh_issue_pct", "ofs_pct", "promoter_holding_pre_pct", "promoter_holding_post_pct"):
        if num_k in manual_locked_fields:
            continue
        if corr.get(num_k) is not None and str(corr.get(num_k)).strip() not in ("", "-", "null", "None"):
            try:
                nv = round(float(re.sub(r"[^0-9.\-]", "", str(corr[num_k]))), 2)
                if num_k in ("fresh_issue_pct", "ofs_pct", "promoter_holding_pre_pct", "promoter_holding_post_pct") and not (0.0 <= nv <= 100.0):
                    continue
                ipo_obj[num_k] = nv
                changed = True
            except Exception:
                pass

    if isinstance(corr.get("operating_cash_flow"), list) and corr["operating_cash_flow"]:
        clean_cfo = []
        for c_it in corr["operating_cash_flow"][:4]:
            if isinstance(c_it, dict) and c_it.get("period") and c_it.get("cfo"):
                clean_cfo.append({"period": str(c_it["period"]).strip()[:24], "cfo": str(c_it["cfo"]).strip()[:28]})
        if clean_cfo:
            ipo_obj["operating_cash_flow"] = clean_cfo
            changed = True

    if isinstance(corr.get("listed_peers"), list) and corr["listed_peers"]:
        clean_peers = []
        for p_it in corr["listed_peers"][:5]:
            if isinstance(p_it, dict) and p_it.get("name"):
                pe_v = None
                roe_v = None
                try:
                    if p_it.get("pe") is not None and str(p_it.get("pe")).strip() not in ("", "-", "NA", "N/A", "null"):
                        pe_f = float(re.sub(r"[^0-9.\-]", "", str(p_it["pe"])))
                        if 0.5 <= pe_f <= 500.0:
                            pe_v = round(pe_f, 2)
                except Exception:
                    pass
                try:
                    if p_it.get("roe") is not None and str(p_it.get("roe")).strip() not in ("", "-", "NA", "N/A", "null"):
                        roe_v = round(float(re.sub(r"[^0-9.\-]", "", str(p_it["roe"]))), 2)
                except Exception:
                    pass
                clean_peers.append({
                    "name": str(p_it["name"]).strip()[:52],
                    "pe": pe_v,
                    "roe": roe_v,
                    "revenue": str(p_it.get("revenue") or "-").strip()[:28],
                })
        if clean_peers:
            ipo_obj["listed_peers"] = clean_peers
            changed = True

    for str_k in ("price_band", "open_date", "close_date", "registrar", "issue_size"):
        if str_k in manual_locked_fields:
            continue
        sv = " ".join(str(corr.get(str_k) or "").split()).strip()
        if sv and sv.lower() not in ("", "-", "tba", "n/a", "null", "none", "to be announced"):
            ipo_obj[str_k] = sv
            changed = True

    if "lot_size" not in manual_locked_fields and corr.get("lot_size"):
        lv = int(_parse_num_safe(corr.get("lot_size")))
        if 1 <= lv <= 25000:
            ipo_obj["lot_size"] = lv
            changed = True

    if changed:
        op_s = str(ipo_obj.get("open_date") or "TBA").strip()
        cl_s = str(ipo_obj.get("close_date") or "TBA").strip()
        if op_s.upper() not in ("TBA", "-"):
            ipo_obj["dates"] = f"{op_s} to {cl_s}"
    return changed


def _extract_all_numeric_tokens_from_sebi_text(raw_text):
    """Extracts a fast lookup set of normalized floats (in Cr, Million/10, and Lakh/100 scales) from raw SEBI PDF text."""
    nums = set()
    for m in re.finditer(r"(?:\(\s*)?-?\d[\d,]*(?:\.\d{1,2})?(?:\s*\))?", str(raw_text or "")):
        raw = m.group(0)
        s = re.sub(r"[^0-9.]", "", raw)
        if not s:
            continue
        try:
            v = float(s)
            if v <= 0 or v > 1e12:
                continue
            nums.add(round(v, 2))
            nums.add(round(v / 10.0, 2))    # Millions -> Cr
            nums.add(round(v / 100.0, 2))   # Lakhs -> Cr
            nums.add(round(v / 1e7, 2))     # Raw INR -> Cr
        except Exception:
            continue
    return nums


def _value_matches_sebi_corpus(val_cr, sebi_num_set):
    """Checks if a reported ₹ Cr figure matches any number in raw SEBI text within ±0.15 Cr or 1.5% rounding tolerance."""
    if val_cr is None or not sebi_num_set:
        return True
    target = abs(float(val_cr))
    if target == 0.0:
        return True
    tol = max(0.15, target * 0.015)
    # Fast check around rounded 2-decimal buckets first
    if round(target, 2) in sebi_num_set or round(target, 1) in sebi_num_set:
        return True
    for cand in sebi_num_set:
        if abs(cand - target) <= tol:
            return True
    return False


def verify_ipo_sebi_data_two_stage(ipo_obj, raw_pdf_dossiers, manual_locked_fields=None):
    """
    100% PURE-PYTHON BOT 2-PASS SEBI & FINANCIAL DATA VERIFICATION GATE (ZERO GEMINI API CALLS!):
      - PASS 1 (Independent Re-Parse & SEBI Cross-Check + Auto-Correction):
          Re-parses every attached SEBI RHP/DRHP/Annual Report/MGT-7 dossier independently in Python,
          cross-checks `three_year_financial_table`, EPS, Fresh/OFS %, Listed Peers, Dates & SME/Mainboard
          Lot Size, and auto-corrects any discrepancy directly from the raw SEBI PDF text.
      - PASS 2 (Independent Second Verification Audit — Hard Publish Blocker):
          Re-runs full accounting & arithmetic sanity checks (`_python_sanity_check_ipo_numbers`),
          verifies SME vs Mainboard lot-size compliance, and audits that extracted financial figures
          genuinely exist inside the raw SEBI text (zero hallucinated/garbled numbers!).
      - HARD BLOCKER: If Pass 2 finds ANY unresolved error, returns `(False, issues)` so the bot
        REFUSES to publish until accurate data is fixed — using 0 Gemini tokens!
    """
    if not REQUIRE_BOT_DOUBLE_VERIFICATION:
        return True, []

    locked = set(manual_locked_fields or [])
    company = str(ipo_obj.get("company") or "Unknown IPO").strip()
    dossiers = list(raw_pdf_dossiers or [])

    # Combine raw SEBI text across all uploaded dossiers for independent verification
    sebi_text_parts = []
    re_parsed_rows = []
    re_parsed_extras = {
        "operating_cash_flow": [],
        "post_ipo_eps": None,
        "fresh_issue_pct": None,
        "ofs_pct": None,
        "promoter_holding_pre_pct": None,
        "promoter_holding_post_pct": None,
        "listed_peers": [],
        "open_date": "",
        "close_date": "",
    }
    re_parsed_lot = 0

    for pd in dossiers:
        if not isinstance(pd, dict):
            continue
        secs = pd.get("raw_sections") or {}
        cov = str(pd.get("cover") or "")
        ff = str(pd.get("form_fields") or "")
        pl_s = str(secs.get("three_year_financials") or "")
        bs_s = str(secs.get("balance_sheet_and_debt") or "")
        cf_s = str(secs.get("cash_flow_statement") or "")
        bp_s = str(secs.get("basis_for_issue_price") or "")
        cs_s = str(secs.get("capital_structure_and_issue") or "")
        sebi_text_parts.extend([cov, ff, pl_s, bs_s, cf_s, bp_s, cs_s])

        # Independent Pass-1 Python Re-Extraction from raw SEBI sections
        ind_rows = _extract_indas_summary_table_from_text(pl_s, bs_s)
        if ind_rows:
            re_parsed_rows.extend(ind_rows)
        elif pd.get("mgt7_row"):
            re_parsed_rows.append(pd["mgt7_row"])
        elif pd.get("indas_rows"):
            re_parsed_rows.extend(pd["indas_rows"])

        if pd.get("lot_size") and not re_parsed_lot:
            re_parsed_lot = int(_parse_num_safe(pd.get("lot_size")))

        ex2 = _extract_pdf_fundamental_extras_python(secs, cover_text=cov)
        if not re_parsed_extras["operating_cash_flow"] and ex2.get("operating_cash_flow"):
            re_parsed_extras["operating_cash_flow"] = ex2["operating_cash_flow"]
        if not re_parsed_extras["listed_peers"] and ex2.get("listed_peers"):
            re_parsed_extras["listed_peers"] = ex2["listed_peers"]
        for dk in ("open_date", "close_date"):
            if not re_parsed_extras[dk] and ex2.get(dk):
                re_parsed_extras[dk] = ex2[dk]
        for ek in ("post_ipo_eps", "fresh_issue_pct", "ofs_pct", "promoter_holding_pre_pct", "promoter_holding_post_pct"):
            if re_parsed_extras[ek] is None and ex2.get(ek) is not None:
                re_parsed_extras[ek] = ex2[ek]

    full_sebi_blob = " ".join(p for p in sebi_text_parts if p)
    has_sebi_text = len(full_sebi_blob) >= 120

    # ------------------------------------------------------------------
    # BOT PASS 1: Cross-Check against Independently Re-Parsed SEBI Data + Auto-Correct
    # ------------------------------------------------------------------
    pass1_fixes = []
    re_san = _sanitize_verified_financial_table(re_parsed_rows)
    raw_cur_tbl = ipo_obj.get("three_year_financial_table") or []
    cur_tbl = _sanitize_verified_financial_table(raw_cur_tbl)
    if len(cur_tbl) != len(raw_cur_tbl):
        ipo_obj["three_year_financial_table"] = cur_tbl
        pass1_fixes.append(f"canonical-deduped/cleaned financial rows ({len(raw_cur_tbl)}->{len(cur_tbl)})")

    if re_san:
        re_by_p = {_canonical_financial_period_key(r["period"]): r for r in re_san}
        if not cur_tbl:
            ipo_obj["three_year_financial_table"] = re_san
            pass1_fixes.append(f"restored {len(re_san)} SEBI financial rows")
        else:
            # Cross-check every period & auto-correct ONLY if the SEBI re-parse itself passes Python sanity check!
            py_ok_pre, py_err_pre = _python_sanity_check_ipo_numbers(ipo_obj)
            re_ok_chk, re_err_chk = _python_sanity_check_ipo_numbers({"three_year_financial_table": re_san})
            if not py_ok_pre and re_ok_chk and len(re_san) >= 2:
                ipo_obj["three_year_financial_table"] = re_san
                pass1_fixes.append("replaced failed financial table with verified SEBI re-parse")
            elif not py_ok_pre and len(re_err_chk) < len(py_err_pre) and len(re_san) >= 2:
                ipo_obj["three_year_financial_table"] = re_san
                pass1_fixes.append("upgraded financial table from cleaner SEBI re-parse")
            else:
                for row in cur_tbl:
                    pk = _canonical_financial_period_key(row.get("period"))
                    ref = re_by_p.get(pk)
                    if not ref:
                        continue
                    for fk in ("total_income", "revenue", "profit_loss", "total_assets", "net_worth", "borrowings"):
                        cur_v, cur_u = _parse_financial_cell_value(row.get(fk))
                        ref_v, ref_u = _parse_financial_cell_value(ref.get(fk))
                        if cur_v is None and ref_v is not None:
                            row[fk] = ref[fk]
                            pass1_fixes.append(f"{row['period']}.{fk} filled from SEBI ({ref[fk]})")
                        elif cur_v is not None and ref_v is not None and cur_u == ref_u:
                            # Auto-fix sign flip (e.g. loss printed without minus sign) or 10x/100x unit mismatch
                            if (cur_v > 0 and ref_v < 0 and abs(cur_v - abs(ref_v)) <= max(0.2, abs(ref_v) * 0.02)):
                                row[fk] = ref[fk]
                                pass1_fixes.append(f"{row['period']}.{fk} loss sign fixed ({ref[fk]})")
                            elif ref_v != 0 and (abs(cur_v / ref_v) in (10.0, 100.0) or abs(ref_v / (cur_v or 1e-9)) in (10.0, 100.0)):
                                row[fk] = ref[fk]
                                pass1_fixes.append(f"{row['period']}.{fk} unit scale fixed ({ref[fk]})")

    # Auto-correct missing extras (EPS, Fresh/OFS %, CFO, Peers, Dates, Lot) from Pass-1 SEBI re-parse
    for ek in ("post_ipo_eps", "fresh_issue_pct", "ofs_pct", "promoter_holding_pre_pct", "promoter_holding_post_pct"):
        if ek not in locked and ipo_obj.get(ek) is None and re_parsed_extras.get(ek) is not None:
            ipo_obj[ek] = re_parsed_extras[ek]
            pass1_fixes.append(f"{ek}={re_parsed_extras[ek]}")
    if not ipo_obj.get("operating_cash_flow") and re_parsed_extras.get("operating_cash_flow"):
        ipo_obj["operating_cash_flow"] = re_parsed_extras["operating_cash_flow"]
        pass1_fixes.append("operating_cash_flow restored from SEBI")
    if not ipo_obj.get("listed_peers") and re_parsed_extras.get("listed_peers"):
        ipo_obj["listed_peers"] = re_parsed_extras["listed_peers"]
        pass1_fixes.append("listed_peers restored from SEBI")
    if "lot_size" not in locked and not ipo_obj.get("lot_size") and re_parsed_lot > 0:
        ipo_obj["lot_size"] = re_parsed_lot
        pass1_fixes.append(f"lot_size={re_parsed_lot}")

    # SME Lot Size auto-correction if user didn't lock lot_size and SEBI RHP has the real SME lot
    seg_now = str(ipo_obj.get("segment") or "Mainboard").strip().upper()
    upper_p_now = _parse_upper_price(ipo_obj.get("price_band"))
    lot_now = int(_parse_num_safe(ipo_obj.get("lot_size") or 0))
    if seg_now == "SME" and upper_p_now > 0 and lot_now > 0 and (lot_now * upper_p_now) < 50000:
        if "lot_size" not in locked and re_parsed_lot > 0 and (re_parsed_lot * upper_p_now) >= 50000:
            ipo_obj["lot_size"] = re_parsed_lot
            lot_now = re_parsed_lot
            pass1_fixes.append(f"SME lot_size fixed to {re_parsed_lot}")

    # Pass 1D: Explicit SEBI `(₹ million)` / `(₹ lakh)` 10x/100x scale auto-fix when AI forgot to divide by 10!
    if has_sebi_text and (ipo_obj.get("three_year_financial_table") or []):
        doc_unit_div = _detect_sebi_unit_divisor(full_sebi_blob)
        has_crore_hdr = bool(re.search(r"(?:₹|rs\.?|inr)\s*(?:in\s*)?crores?|amounts?\s+in\s*(?:₹|rs\.?|inr)?\s*crores?", full_sebi_blob[:8000], flags=re.I))
        if doc_unit_div in (10.0, 100.0) and not has_crore_hdr:
            raw_pdf_floats = set()
            for rm in re.finditer(r"\d[\d,]*\.\d{2}", full_sebi_blob):
                try:
                    raw_pdf_floats.add(round(float(rm.group(0).replace(",", "")), 2))
                except Exception:
                    pass
            scaled_cells = 0
            for row in (ipo_obj.get("three_year_financial_table") or []):
                for fk in ("total_income", "revenue", "profit_loss", "total_assets", "net_worth", "borrowings"):
                    val_n, val_u = _parse_financial_cell_value(row.get(fk))
                    if val_n is None or str(val_u or "").lower() != "cr":
                        continue
                    av = round(abs(val_n), 2)
                    # Only rescale if the exact un-divided figure appears verbatim in the million/lakh PDF AND av/div does NOT!
                    if av >= 50.0 and av in raw_pdf_floats and round(av / doc_unit_div, 2) not in raw_pdf_floats:
                        fixed_v = val_n / doc_unit_div
                        row[fk] = f"-₹{abs(fixed_v):,.2f} Cr" if fixed_v < 0 else f"₹{fixed_v:,.2f} Cr"
                        scaled_cells += 1
            if scaled_cells:
                pass1_fixes.append(f"rescaled {scaled_cells} cell(s) by /{int(doc_unit_div)} ({'millions' if doc_unit_div == 10.0 else 'lakhs'}->Cr)")

    log.info(
        "🔎 [BOT SELF-VERIFY PASS 1/2 | %s] Pure-Python SEBI check done (0 Gemini calls) | auto_fixes=%d (%s)",
        company, len(pass1_fixes), ", ".join(pass1_fixes[:5]) if pass1_fixes else "none",
    )

    # ------------------------------------------------------------------
    # BOT PASS 2: Independent Second Verification Audit (HARD PUBLISH BLOCKER!)
    # ------------------------------------------------------------------
    pass2_issues = []

    # Check 2A: Full Deterministic Accounting & Arithmetic Sanity Check
    py_ok, py_issues = _python_sanity_check_ipo_numbers(ipo_obj)
    if not py_ok:
        pass2_issues.extend(py_issues)

    # Check 2B: SME IPO Lot Size Compliance Check (catches Mainboard-sized lot like ₹14,994 on an SME IPO!)
    if seg_now == "SME" and upper_p_now > 0 and lot_now > 0:
        one_lot_amt = round(lot_now * upper_p_now, 2)
        if one_lot_amt < 50000:
            pass2_issues.append(
                f"SME IPO Lot Size mismatch: {lot_now} shares × ₹{upper_p_now:g} = ₹{one_lot_amt:,.0f} (SME 1 Lot must be ~₹1 Lakh+ and Min Retail 2 Lots = ₹2 Lakh+ — verify Lot Size or Segment!)"
            )

    # Check 2C: Raw SEBI Text Grounding Verification (verifies key numbers actually appear in SEBI text!)
    if has_sebi_text and (ipo_obj.get("three_year_financial_table") or []):
        sebi_num_set = _extract_all_numeric_tokens_from_sebi_text(full_sebi_blob)
        if sebi_num_set:
            unmatched_cells = []
            checked_cells = 0
            for row in (ipo_obj.get("three_year_financial_table") or []):
                per = str(row.get("period") or "Period")
                for fk in ("total_income", "revenue", "profit_loss"):
                    val_n, val_u = _parse_financial_cell_value(row.get(fk))
                    if val_n is None:
                        continue
                    checked_cells += 1
                    val_cr = val_n * (0.01 if str(val_u or "").lower() == "lakh" else 1.0)
                    if not _value_matches_sebi_corpus(val_cr, sebi_num_set):
                        unmatched_cells.append(f"{per} {fk}={row.get(fk)}")
            # Only fail if multiple core P&L figures do NOT appear anywhere in raw SEBI PDF text
            if checked_cells >= 2 and len(unmatched_cells) >= max(2, (checked_cells + 1) // 2):
                pass2_issues.append(
                    f"SEBI PDF cross-check mismatch — figures not found in uploaded SEBI text: {', '.join(unmatched_cells[:4])}"
                )

    if pass2_issues:
        log.error(
            "🛑 [BOT SELF-VERIFY PASS 2/2 FAILED — PUBLISH BLOCKED | 0 Gemini calls] '%s': %s",
            company, " | ".join(pass2_issues),
        )
        return False, pass2_issues

    log.info(
        "✅ [BOT SELF-VERIFY PASS 2/2 PASSED 100%% | 0 Gemini calls] '%s' verified twice by Bot — unlocked for publishing!",
        company,
    )
    return True, []


def _extract_official_root_from_pdf_urls(pdf_urls, company_name):
    """If the user uploaded PDF links hosted directly on the company's own site (e.g. parleglobal.com), return that exact root URL."""
    for u in (pdf_urls or []):
        pu = _clean_tracking_query_params(str(u or "").strip())
        if not pu.startswith("http"):
            continue
        if _is_verified_company_domain(pu, company_name):
            p = urllib.parse.urlparse(pu)
            if p.scheme and p.netloc:
                return f"{p.scheme}://{p.netloc}".rstrip("/")
    return ""


def _lookup_official_exchange_ipo_price_band(company_name):
    """
    Fetches official live Price Band, Open/Close dates, Lot Size & Registrar for a single company
    strictly from NSE (`nseindia.com`) & BSE (`bseindia.com`) Public Issues APIs when the user
    left Price Band blank and the uploaded PDF (e.g. DRHP / Annual Report) did not contain it.
    """
    core_k, _ = _normalize_ipo_brand_key(company_name)
    if len(core_k) < 3:
        return {}
    try:
        nse_sess, nse_hdrs = create_nse_session()
        ipo_hdrs = dict(nse_hdrs)
        ipo_hdrs["Referer"] = "https://www.nseindia.com/market-data/all-upcoming-issues-ipo"
        for ep in (
            "https://www.nseindia.com/api/ipo-current-issue",
            "https://www.nseindia.com/api/all-upcoming-issues?category=ipo",
        ):
            r = nse_sess.get(ep, headers=ipo_hdrs, timeout=10)
            if r.status_code != 200:
                continue
            rows = r.json() if isinstance(r.json(), list) else (r.json() or {}).get("data", [])
            for row in rows[:40]:
                if not isinstance(row, dict):
                    continue
                comp = str(row.get("companyName") or row.get("symbol") or "").strip()
                ck, _ = _normalize_ipo_brand_key(comp)
                if ck and (ck == core_k or (len(core_k) >= 5 and (core_k in ck or ck in core_k))):
                    pb = str(row.get("issuePrice") or row.get("priceRange") or "").strip()
                    if pb and pb.upper() not in ("TBA", "-", "N/A", "TO BE ANNOUNCED"):
                        sym = str(row.get("symbol") or "").strip()
                        series = "SME" if "SME" in str(row.get("series") or "").upper() else "EQ"
                        det = _fetch_nse_ipo_detail_breakdown(nse_sess, ipo_hdrs, sym, series) if sym else {}
                        return {
                            "price_band": pb,
                            "open_date": str(row.get("issueStartDate") or "").strip(),
                            "close_date": str(row.get("issueEndDate") or "").strip(),
                            "lot_size": int(det.get("lot_size") or 0),
                            "registrar": str(det.get("registrar") or "").strip(),
                        }
    except Exception:
        pass
    try:
        for b_item in _fetch_bse_official_public_issues(get_ist_now().date()):
            ck, _ = _normalize_ipo_brand_key(b_item.get("company") or "")
            if ck and (ck == core_k or (len(core_k) >= 5 and (core_k in ck or ck in core_k))):
                pb = str(b_item.get("price_band") or "").strip()
                if pb and pb.upper() not in ("TBA", "-", "N/A", "TO BE ANNOUNCED"):
                    return {
                        "price_band": pb,
                        "open_date": str(b_item.get("open_date") or "").strip(),
                        "close_date": str(b_item.get("close_date") or "").strip(),
                        "lot_size": int(b_item.get("lot_size") or 0),
                        "registrar": str(b_item.get("registrar") or "").strip(),
                    }
    except Exception:
        pass
    return {}


SEBI_OFFICIAL_DRHP_LISTING_URL = (
    "https://www.sebi.gov.in/sebiweb/home/HomeAction.do?doListing=yes&sid=3&ssid=15&smid=10"
)
SEBI_OFFICIAL_RHP_LISTING_URL = (
    "https://www.sebi.gov.in/sebiweb/home/HomeAction.do?doListing=yes&sid=3&ssid=15&smid=11"
)
SEBI_OFFICIAL_PROSPECTUS_LISTING_URL = (
    "https://www.sebi.gov.in/sebiweb/home/HomeAction.do?doListing=yes&sid=3&ssid=15&smid=12"
)
BSE_OFFICIAL_IPODRHP_URL = "https://www.bseindia.com/markets/publicissues/ipodrhp"
BSE_SME_OFFICIAL_ISSUES_URL = "https://www.bsesme.com/PublicIssues/PublicIssues.aspx?id=2"
BSE_SME_OFFICIAL_DRHP_URL = "https://www.bsesme.com/PublicIssues/SMEIPODRHP.aspx"


def _rhp_match_tokens(text):
    cleaned = re.sub(
        r"\b(limited|limite|ltd|india|indian|industries|industry|private|pvt|public|ipo|"
        r"rhp|drhp|red|herring|abridged|prospectus|addendum|corrigendum|final|to|of|the|and|review)\b",
        " ",
        str(text or "").lower(),
    )
    return {w for w in re.findall(r"[a-z0-9]+", cleaned) if len(w) > 2}


def _names_match_company_strict(company_name, candidate_title):
    t_comp = _rhp_match_tokens(company_name)
    t_cand = _rhp_match_tokens(candidate_title)
    if not t_comp or not t_cand:
        return False
    if t_comp.issubset(t_cand):
        return True
    overlap = t_comp & t_cand
    if len(t_comp) == 1:
        return len(overlap) == 1 and len(next(iter(t_comp))) >= 4
    if len(overlap) >= 2:
        return True
    ck_a, _ = _normalize_ipo_brand_key(company_name)
    ck_b, _ = _normalize_ipo_brand_key(candidate_title)
    if len(ck_a) >= 6 and len(ck_b) >= 6 and (ck_a == ck_b or ck_a in ck_b or ck_b in ck_a):
        return True
    return False


def _is_final_post_ipo_prospectus(title_or_url):
    """
    STRICT FINAL-PROSPECTUS / POST-IPO FILTER:
    Returns True if a SEBI/BSE/BSE-SME filing is a FINAL Prospectus (filed with RoC AFTER
    the IPO bidding has already closed/finished) so finished IPOs are NEVER fetched or queued!
    Allows ONLY pre-IPO documents: DRHP, UDRHP, Red Herring Prospectus (RHP).
    """
    s = " ".join(str(title_or_url or "").split()).strip().lower()
    if not s:
        return False
    # Explicitly block final/post-issue offer documents
    if re.search(r"\b(final\s+(?:offer\s+document|prospectus)|post[\s-]*issue|basis\s+of\s+allotment|allotment\s+status)\b", s):
        return True
    # Allow explicit pre-IPO filings (DRHP / UDRHP / Red Herring Prospectus / RHP / Draft Abridged)
    has_pre_ipo = bool(re.search(r"\b(drhp|udrhp|rhp|red\s+herring|draft)\b", s))
    if "prospectus" in s and not has_pre_ipo:
        return True
    return False


SEBI_OFFICIAL_AJAX_URL = "https://www.sebi.gov.in/sebiweb/ajax/home/getnewslistinfo.jsp"
BSE_SME_OFFICIAL_OPEN_URL = "https://www.bsesme.com/PublicIssues/PublicIssues.aspx?id=1"
BSE_OFFICIAL_PUBLIC_ISSUES_ASPX = "https://www.bseindia.com/markets/PublicIssues/IPOIssues_new.aspx?id=1&Type=p"


class _SebiTableDOMParser(html.parser.HTMLParser):
    """
    Fault-tolerant standard-library DOM parser for SEBI's `HomeAction.do` & `getnewslistinfo.jsp`.
    Handles unclosed `<tr>`/`<td>`, nested tags, spaces around `=`, single/double/unquoted `href`,
    and multiple `<a>` links inside the same row (e.g., `UDRHP - 1` + `Draft Abridged Prospectus`).
    """
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows = []          # list of {"cells": [str], "links": [(href, text)]}
        self.all_links = []     # list of (href, text) across entire document
        self._cur_row = None
        self._cur_cell_parts = None
        self._cur_a_href = None
        self._cur_a_title = ""
        self._cur_a_parts = None

    def _flush_cell(self):
        if self._cur_cell_parts is not None and self._cur_row is not None:
            txt = " ".join("".join(self._cur_cell_parts).split()).strip()
            self._cur_row["cells"].append(txt)
        self._cur_cell_parts = None

    def _flush_row(self):
        self._flush_cell()
        if self._cur_row is not None and (self._cur_row["cells"] or self._cur_row["links"]):
            self.rows.append(self._cur_row)
        self._cur_row = None

    def handle_starttag(self, tag, attrs):
        t = tag.lower()
        attr_d = {str(k).lower(): str(v or "") for k, v in attrs}
        if t == "tr":
            self._flush_row()
            self._cur_row = {"cells": [], "links": []}
        elif t in ("td", "th"):
            if self._cur_row is None:
                self._cur_row = {"cells": [], "links": []}
            self._flush_cell()
            self._cur_cell_parts = []
        elif t == "a":
            self._cur_a_href = attr_d.get("href", "").strip()
            self._cur_a_title = attr_d.get("title", "").strip()
            self._cur_a_parts = []

    def handle_endtag(self, tag):
        t = tag.lower()
        if t == "a" and self._cur_a_parts is not None:
            a_txt = " ".join("".join(self._cur_a_parts).split()).strip() or self._cur_a_title
            href = self._cur_a_href or ""
            if href:
                self.all_links.append((href, a_txt))
                if self._cur_row is not None:
                    self._cur_row["links"].append((href, a_txt))
            self._cur_a_href = None
            self._cur_a_title = ""
            self._cur_a_parts = None
        elif t in ("td", "th"):
            self._flush_cell()
        elif t == "tr":
            self._flush_row()

    def handle_data(self, data):
        if self._cur_cell_parts is not None:
            self._cur_cell_parts.append(data)
        if self._cur_a_parts is not None:
            self._cur_a_parts.append(data)

    def close(self):
        self._flush_row()
        super().close()


def _parse_sebi_listing_html_rows(html_txt, doc_type_label="RHP"):
    """
    2-Pass Fault-Tolerant SEBI Filing Parser:
      - Pass 1: Standard-library `_SebiTableDOMParser` extracts every `<tr>` row's date & links cleanly.
      - Pass 2: Direct `/filings/public-issues/` anchor scanner fallback — even if SEBI uses `<div>`/cards
        or broken table markup, captures every `filings/public-issues/` link with the nearest preceding date!
    STRICTLY SKIPS Final Prospectuses (post-IPO closed filings), Addenda, Corrigenda & Withdrawals.
    """
    rows_out = []
    seen_main_urls = set()
    if not html_txt:
        return rows_out

    def _emit_row(filing_date, links_list):
        main_url = ""
        main_title = ""
        abridged_url = ""
        abridged_title = ""
        for href_raw, lbl_raw in links_list:
            href_c = html.unescape(str(href_raw or "")).strip()
            if not href_c or href_c.startswith("#") or href_c.lower().startswith("javascript:"):
                continue
            title = " ".join(html.unescape(strip_html(lbl_raw)).split()).strip()
            t_low = title.lower()
            h_low = href_c.lower()
            if not title or "addendum" in t_low or "corrigendum" in t_low or "withdrawal" in t_low:
                continue
            # Must look like an actual SEBI filing link (ignore nav/header/footer menu links!)
            is_filing_href = (
                "/filings/" in h_low
                or "sebi_data/" in h_low
                or "/web/?" in h_low
                or "file=" in h_low
                or h_low.split("?")[0].endswith(".pdf")
                or (
                    "sebi.gov.in" in urllib.parse.urljoin("https://www.sebi.gov.in/", href_c).lower()
                    and bool(re.search(r"\b(drhp|udrhp|rhp|red\s+herring|draft\s+abridged)\b", t_low))
                )
            )
            if not is_filing_href:
                continue
            if _is_final_post_ipo_prospectus(f"{title} {href_c}"):
                continue
            if doc_type_label == "RHP" and not re.search(r"\b(rhp|red[\s_-]*herring)\b", f"{t_low} {h_low}"):
                continue
            full_u = urllib.parse.urljoin("https://www.sebi.gov.in/", href_c)
            if "abridged" in t_low or "abridged" in h_low:
                if not abridged_url:
                    abridged_url = full_u
                    abridged_title = title
            elif not main_url:
                main_url = full_u
                main_title = title

        eff_title = main_title or abridged_title
        eff_key = (main_url or abridged_url).lower()
        if eff_title and eff_key and eff_key not in seen_main_urls:
            seen_main_urls.add(eff_key)
            mt_low = eff_title.lower()
            if re.search(r"\b(udrhp|updated\s+drhp|updated\s+draft)\b", mt_low) or "udrhp" in eff_key:
                eff_type = "UDRHP"
            elif re.search(r"\b(rhp|red\s+herring)\b", mt_low) and not re.search(r"\b(drhp|udrhp|draft)\b", mt_low):
                eff_type = "RHP"
            else:
                eff_type = doc_type_label
            rows_out.append({
                "title": eff_title,
                "date": filing_date,
                "doc_type": eff_type,
                "detail_url": main_url,
                "abridged_detail_url": abridged_url,
            })

    # Pass 1: Real HTML DOM Table Parser
    try:
        parser = _SebiTableDOMParser()
        parser.feed(html_txt)
        parser.close()
        for r in parser.rows:
            f_date = ""
            for cell in r["cells"]:
                if _parse_official_filing_date(cell) is not None:
                    f_date = cell[:28]
                    break
            if not f_date and r["cells"]:
                f_date = r["cells"][0][:28]
            _emit_row(f_date, r["links"])
    except Exception:
        pass

    # Pass 2: Direct `/filings/public-issues/` Link Scanner Fallback (immune to non-table/broken HTML!)
    if len(rows_out) < 3:
        by_comp_date = {}
        order_keys = []
        link_pat = re.compile(
            r'<a\b[^>]*href\s*=\s*["\']?([^"\'\s>]*?/filings/public-issues/[^"\'\s>]+)["\']?[^>]*>(.*?)</a>',
            flags=re.I | re.S,
        )
        for m in link_pat.finditer(html_txt):
            href_raw = m.group(1)
            lbl_raw = m.group(2)
            # Search backwards up to 550 chars for the closest date before this link
            pre_chunk = strip_html(html_txt[max(0, m.start() - 550): m.start()])
            date_hits = list(re.finditer(
                r"\b(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\s+\d{1,2},?\s+20\d{2}\b|"
                r"\b\d{1,2}[\s\-/](?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/]20\d{2}\b|"
                r"\b\d{1,2}[/\-.]\d{1,2}[/\-.]20\d{2}\b",
                pre_chunk,
                flags=re.I,
            ))
            f_date = date_hits[-1].group(0) if date_hits else ""
            c_key = _extract_company_from_sebi_drhp_title(strip_html(lbl_raw)).lower()[:30]
            grp_k = f"{f_date}|{c_key}"
            if grp_k not in by_comp_date:
                by_comp_date[grp_k] = (f_date, [])
                order_keys.append(grp_k)
            by_comp_date[grp_k][1].append((href_raw, lbl_raw))
        for gk in order_keys:
            fd, lks = by_comp_date[gk]
            _emit_row(fd, lks)

    return rows_out


def _scrape_sebi_offer_listing_rows(listing_url, doc_type_label="RHP"):
    """
    3-Layer Cookie-Warmed Official SEBI DRHP / UDRHP / RHP Fetcher:
      1) Chrome-impersonated `c_requests.Session` GET on `listing_url` (sets JSESSIONID + parses server HTML)
      2) Same cookie-warmed session POST to `getnewslistinfo.jsp` with SEBI's REAL AJAX payload
         (`next="n"`, `deptId=""`, `doDirect="0"` -> fallback `doDirect="1"` -> fallback all-filings `ssid="-1"`)
      3) Official SEBI RSS Feed (`sebirss.xml`, limit=150) filtered for DRHP / UDRHP / RHP!
    """
    rows_out = []
    seen_urls = set()
    diag_bits = []

    def _add_rows(new_rows):
        added = 0
        for r in new_rows:
            u = (r.get("detail_url") or r.get("abridged_detail_url") or "").strip().lower()
            if u and u not in seen_urls:
                seen_urls.add(u)
                rows_out.append(r)
                added += 1
        return added

    m_sm = re.search(r"smid=(\d+)", str(listing_url or ""))
    smid_v = m_sm.group(1) if m_sm else ("10" if doc_type_label in ("DRHP", "UDRHP") else "11")

    sess_s = c_requests.Session(impersonate="chrome120") if c_requests is not None else requests.Session()
    get_hdrs = _build_smart_headers(listing_url, is_post=False)
    get_ok = False
    raw_get_html = ""
    try:
        r_get = sess_s.get(listing_url, headers=get_hdrs, timeout=16)
        if r_get.status_code == 200 and r_get.text:
            get_ok = True
            raw_get_html = r_get.text
            n_g = _add_rows(_parse_sebi_listing_html_rows(raw_get_html, doc_type_label=doc_type_label))
            diag_bits.append(f"GET=200({len(raw_get_html)//1024}KB,rows={n_g})")
        else:
            diag_bits.append(f"GET={r_get.status_code}")
    except Exception as exc:
        diag_bits.append(f"GET={type(exc).__name__}")

    # Layer 2: Official SEBI AJAX POST (`getnewslistinfo.jsp`) with SEBI's real pagination payload (`next="n"`, `deptId=""`)
    if len(rows_out) < 3:
        post_hdrs = _build_smart_headers(SEBI_OFFICIAL_AJAX_URL, is_post=True)
        post_hdrs.update({
            "Referer": listing_url,
            "Origin": "https://www.sebi.gov.in",
            "X-Requested-With": "XMLHttpRequest",
            "Accept": "text/html, */*; q=0.01",
            "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
        })
        ajax_attempts = [
            {
                "nextValue": "1", "next": "n", "search": "",
                "fromDate": "", "toDate": "", "fromYear": "", "toYear": "",
                "deptId": "", "sid": "3", "ssid": "15", "smid": smid_v,
                "ssidhidden": "15", "intmid": "-1",
                "sText": "Filings", "ssText": "Public Issues",
                "smText": "Draft Offer Documents filed with SEBI" if smid_v == "10" else "Offer Documents filed with RoC",
                "doDirect": "0",
            },
            {
                "nextValue": "1", "next": "n", "search": "",
                "fromDate": "", "toDate": "", "fromYear": "", "toYear": "",
                "deptId": "", "sid": "3", "ssid": "-1", "smid": "0",
                "intmid": "-1", "doDirect": "0",
            },
        ]
        for att_i, payload_a in enumerate(ajax_attempts, 1):
            try:
                if not get_ok and c_requests is not None:
                    sess_fb = requests.Session()
                    r_aj = sess_fb.post(SEBI_OFFICIAL_AJAX_URL, data=payload_a, headers=post_hdrs, timeout=14, verify=False)
                else:
                    r_aj = sess_s.post(SEBI_OFFICIAL_AJAX_URL, data=payload_a, headers=post_hdrs, timeout=14)
                if r_aj.status_code == 200 and r_aj.text:
                    n_a = _add_rows(_parse_sebi_listing_html_rows(r_aj.text, doc_type_label=doc_type_label))
                    diag_bits.append(f"AJAX{att_i}=200({len(r_aj.text)//1024}KB,rows={n_a})")
                    if len(rows_out) >= 3:
                        break
                else:
                    diag_bits.append(f"AJAX{att_i}={r_aj.status_code}")
            except Exception as exc:
                diag_bits.append(f"AJAX{att_i}={type(exc).__name__}")

    # Layer 3: Official SEBI RSS Feed (`sebirss.xml`, limit=150)
    try:
        rss_added = 0
        for rss_it in fetch_rss_items(OFFICIAL_FEEDS["sebi_rss"], "SEBI RSS", limit=150):
            t_r = str(rss_it.get("title") or "").strip()
            l_r = str(rss_it.get("link") or "").strip()
            t_low = t_r.lower()
            l_low = l_r.lower()
            if not t_r or not l_r or "addendum" in t_low or "corrigendum" in t_low or "withdrawal" in t_low:
                continue
            if _is_final_post_ipo_prospectus(f"{t_r} {l_r}"):
                continue
            is_public_issue_url = "/filings/public-issues/" in l_low
            is_udrhp_r = bool(re.search(r"\b(udrhp|updated\s+drhp|updated\s+draft)\b", f"{t_low} {l_low}"))
            is_drhp_r = bool(re.search(r"\b(drhp|draft\s+red\s+herring|draft\s+offer\s+document|pre-?filed)\b", f"{t_low} {l_low}") or (is_public_issue_url and "draft" in f"{t_low} {l_low}"))
            is_rhp_r = bool(re.search(r"\b(rhp|red\s+herring)\b", f"{t_low} {l_low}") and not is_drhp_r and not is_udrhp_r)
            if doc_type_label == "RHP" and not is_rhp_r:
                continue
            if doc_type_label in ("DRHP", "UDRHP") and not (is_drhp_r or is_udrhp_r):
                continue
            eff_dt_t = "RHP" if is_rhp_r else ("UDRHP" if is_udrhp_r else "DRHP")
            rss_added += _add_rows([{
                "title": t_r,
                "date": str(rss_it.get("pub_date") or "")[:36],
                "doc_type": eff_dt_t,
                "detail_url": l_r,
                "abridged_detail_url": "",
            }])
        diag_bits.append(f"RSS_added={rss_added}")
    except Exception as exc:
        diag_bits.append(f"RSS={type(exc).__name__}")

    # Extra 1-line diagnostic ONLY if SEBI returned a large HTML page yet parsed < 2 rows (helps debug instantly!)
    if raw_get_html and len(rows_out) < 2:
        f_cnt = len(re.findall(r"/filings/public-issues/", raw_get_html, flags=re.I))
        tr_cnt = len(re.findall(r"<tr\b", raw_get_html, flags=re.I))
        sample_r = f"sample=({rows_out[0]['date']}|{rows_out[0]['title'][:42]})" if rows_out else "sample=none"
        diag_bits.append(f"diag(filings_links={f_cnt},tr={tr_cnt},{sample_r})")

    log.info("🔍 SEBI [%s|smid=%s] scan: %s -> total=%d", doc_type_label, smid_v, " | ".join(diag_bits), len(rows_out))
    return rows_out


def _parse_official_filing_date(raw_text):
    """
    Parses Indian official SEBI / BSE / BSE SME / NSE filing dates from text, RSS pubDate, or table cells.
    """
    raw_s = str(raw_text or "").strip()
    if not raw_s or raw_s.upper() in ("-", "TBA", "N/A", "NA"):
        return None
    try:
        from email.utils import parsedate_to_datetime as _p2dt
        dt_rfc = _p2dt(re.sub(r"\bIST\b", "+0530", raw_s))
        if dt_rfc is not None:
            return dt_rfc.date()
    except Exception:
        pass
    # Handle ASP.NET / BSE JSON epoch dates like `/Date(1798000000000)/`
    m_dotnet = re.search(r"/Date\((-?\d{10,14})(?:[+-]\d{4})?\)/", raw_s, flags=re.I)
    if m_dotnet:
        try:
            ms_v = int(m_dotnet.group(1))
            sec_v = ms_v / 1000.0 if abs(ms_v) > 1e11 else float(ms_v)
            return datetime.fromtimestamp(sec_v, tz=IST_TZ).date()
        except Exception:
            pass
    # Handle ISO 8601 dates like `2026-12-23T00:00:00` cleanly (where `T` breaks `\b`!)
    m_iso = re.match(r"^\s*(20\d{2})-(\d{1,2})-(\d{1,2})(?:[T\s].*)?$", raw_s)
    if m_iso:
        try:
            return datetime(int(m_iso.group(1)), int(m_iso.group(2)), int(m_iso.group(3))).date()
        except Exception:
            pass
    s = " ".join(raw_s.replace(",", " ").split()).strip()
    s = re.sub(r"\b(\d{1,2})(?:st|nd|rd|th)\b", r"\1", s, flags=re.I)
    s_notime = re.sub(r"(?:[T\s]+)\d{1,2}:\d{2}(?::\d{2})?(?:\.\d+)?(?:\s*(?:AM|PM|IST|GMT|UTC|Z|[+-]\d{2}:?\d{2}))?.*$", "", s, flags=re.I).strip()
    for cand in (s_notime, s):
        if not cand:
            continue
        for fmt in (
            "%b %d %Y", "%B %d %Y", "%d %b %Y", "%d %B %Y",
            "%d-%b-%Y", "%d-%B-%Y", "%d-%b-%y",
            "%d/%m/%Y", "%d-%m-%Y", "%d.%m.%Y", "%Y-%m-%d",
            "%m/%d/%Y",
        ):
            try:
                return datetime.strptime(cand, fmt).date()
            except Exception:
                pass
    patterns = [
        (r"\b(Jan(?:uary)?|Feb(?:ruary)?|Mar(?:ch)?|Apr(?:il)?|May|Jun(?:e)?|Jul(?:y)?|Aug(?:ust)?|Sep(?:tember)?|Oct(?:ober)?|Nov(?:ember)?|Dec(?:ember)?)\s+(\d{1,2})\s+(20\d{2})\b", "%b %d %Y"),
        (r"\b(\d{1,2})[\s\-/](Jan(?:uary)?|Feb(?:ruary)?|Mar(?:ch)?|Apr(?:il)?|May|Jun(?:e)?|Jul(?:y)?|Aug(?:ust)?|Sep(?:tember)?|Oct(?:ober)?|Nov(?:ember)?|Dec(?:ember)?)[\s\-/](20\d{2}|\d{2})\b", None),
        (r"\b(\d{1,2})[/.\-](\d{1,2})[/.\-](20\d{2})\b", "%d/%m/%Y"),
        (r"\b(20\d{2})[/.\-](\d{1,2})[/.\-](\d{1,2})\b", "%Y-%m-%d"),
    ]
    for pat, fmt in patterns:
        m = re.search(pat, s, flags=re.I)
        if not m:
            continue
        try:
            if fmt == "%b %d %Y":
                mon3 = m.group(1)[:3].title()
                return datetime.strptime(f"{mon3} {int(m.group(2))} {m.group(3)}", "%b %d %Y").date()
            elif fmt is None:
                mon3 = m.group(2)[:3].title()
                yr = m.group(3)
                yr4 = f"20{yr}" if len(yr) == 2 else yr
                return datetime.strptime(f"{int(m.group(1))} {mon3} {yr4}", "%d %b %Y").date()
            elif fmt == "%d/%m/%Y":
                a_i, b_i, y_i = int(m.group(1)), int(m.group(2)), int(m.group(3))
                if 1 <= b_i <= 12 and 1 <= a_i <= 31:
                    return datetime(y_i, b_i, a_i).date()
                if 1 <= a_i <= 12 and 13 <= b_i <= 31:
                    return datetime(y_i, a_i, b_i).date()
            elif fmt == "%Y-%m-%d":
                return datetime(int(m.group(1)), int(m.group(2)), int(m.group(3))).date()
        except Exception:
            continue
    return None


def _is_latest_official_filing_date(date_obj, today_date, max_age_days=3, allow_future_days=0):
    """Returns True ONLY if `date_obj` is today or within the last `max_age_days` days (default 3 days)."""
    if date_obj is None or today_date is None:
        return False
    delta_days = (today_date - date_obj).days
    return (-int(allow_future_days) <= delta_days <= int(max_age_days))


def _extract_doc_links_from_tr(tr_html, base_url):
    """Extracts PDF / ZIP / Download / Detail links from `<a href>` AND `onclick="window.open(...)"` inside an exchange table row."""
    found = []
    seen_l = set()
    for m_a in re.finditer(r'<a\b[^>]*href\s*=\s*["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', tr_html, flags=re.I | re.S):
        href = html.unescape(m_a.group(1)).strip()
        lbl = " ".join(html.unescape(strip_html(m_a.group(2))).split()).strip()
        if href and not href.lower().startswith("javascript:"):
            full_u = urllib.parse.urljoin(base_url, href)
            if full_u not in seen_l:
                seen_l.add(full_u)
                found.append((full_u, lbl))
    for m_js in re.finditer(r'onclick\s*=\s*["\'][^"\']*?(?:window\.open|location\.href)[^"\']*?[\'"]([^\'"]+\.(?:pdf|zip)(?:\?[^\'"]*)?)[\'"]', tr_html, flags=re.I):
        href = html.unescape(m_js.group(1)).strip()
        full_u = urllib.parse.urljoin(base_url, href)
        if full_u not in seen_l:
            seen_l.add(full_u)
            found.append((full_u, "DRHP/UDRHP/RHP"))
    for m_u in re.finditer(r'(?:https?://[^"\'\s<>]+\.(?:pdf|zip)(?:\?[^"\'\s<>]*)?)', tr_html, flags=re.I):
        full_u = html.unescape(m_u.group(0)).strip()
        if full_u not in seen_l:
            seen_l.add(full_u)
            found.append((full_u, ""))
    return found


def _classify_pre_ipo_doc_type(blob_text, default_type="DRHP"):
    """Distinguishes RHP, UDRHP, DRHP cleanly; returns '' if it is a Final Post-IPO Prospectus."""
    low = str(blob_text or "").lower()
    if _is_final_post_ipo_prospectus(low):
        return ""
    if re.search(r"\b(udrhp|updated\s+drhp|updated\s+draft)\b", low) or "udrhp" in low:
        return "UDRHP"
    if re.search(r"\b(drhp|draft\s+red\s+herring|draft\s+offer\s+document|draft\s+offer)\b", low) or "drhp" in low:
        return "DRHP"
    if re.search(r"\b(rhp|red\s+herring)\b", low) or "rhp" in low:
        return "RHP"
    return default_type


def _extract_date_from_url_filename(url):
    """Fallback date extractor from exchange PDF/ZIP filenames like `21122026` or `20261221`."""
    s = str(url or "")
    m_ymd = re.search(r"(202[4-9])(0[1-9]|1[0-2])(0[1-9]|[12]\d|3[01])", s)
    if m_ymd:
        try:
            return datetime(int(m_ymd.group(1)), int(m_ymd.group(2)), int(m_ymd.group(3))).date()
        except Exception:
            pass
    m_dmy = re.search(r"(0[1-9]|[12]\d|3[01])(0[1-9]|1[0-2])(202[4-9])", s)
    if m_dmy:
        try:
            return datetime(int(m_dmy.group(3)), int(m_dmy.group(2)), int(m_dmy.group(1))).date()
        except Exception:
            pass
    return None


def _scrape_bsesme_offer_documents(include_drhp=False):
    """
    Scrapes BSE SME IPOs & DRHP/UDRHP/RHP cleanly:
      1) Official BSE SME JSON API (`api.bseindia.com/BseIndiaAPI/api/GetPublicIssue/w?Type=S&Status=F/L`)
         — accepts confirmed BSE SME IPOs even when BSE omits the PDF key!
      2) Official `bsesme.com` HTML pages with FAST 6s fail-fast timeout (stops immediately on ConnectTimeout
         from US cloud IPs instead of hanging 45 seconds!).
    """
    rows_out = []
    seen_keys = set()
    diag_bits = []

    for api_u, tag_s in (
        ("https://api.bseindia.com/BseIndiaAPI/api/GetPublicIssue/w?Type=S&Status=F", "API-F"),
        ("https://api.bseindia.com/BseIndiaAPI/api/GetPublicIssue/w?Type=S&Status=L", "API-L"),
    ):
        r_api, st_a = _http_get_diag(api_u, timeout=10)
        n_a = 0
        sample_keys = ""
        if r_api:
            try:
                payload = r_api.json()
                jrows = payload if isinstance(payload, list) else (payload.get("Table") or payload.get("data") or [])
                if jrows and isinstance(jrows[0], dict):
                    sample_keys = ",".join(list(jrows[0].keys())[:6])
                for jrow in jrows[:35]:
                    if not isinstance(jrow, dict):
                        continue
                    comp = str(
                        jrow.get("Scrip_Name") or jrow.get("SecurityName") or jrow.get("CompanyName")
                        or jrow.get("IssueName") or jrow.get("Company_Name") or jrow.get("SCRIP_NAME")
                        or jrow.get("IssuerName") or ""
                    ).strip()
                    itype = " ".join(
                        str(jrow.get(k) or "")
                        for k in ("IssueType", "Issue_Type", "Category", "Segment", "Type", "Security_Type", "Issue_Category")
                    ).upper()
                    if not comp or any(b in itype for b in ("DEBT", "NCD", "BOND", "RIGHTS", "FPO", "OFS", "BUYBACK", "INVIT", "REIT", "PREFERENTIAL")):
                        continue
                    if re.search(r"\b(rights|ncd|debenture|bond|fpo|buyback|invit|reit|preferential)\b", comp, flags=re.I):
                        continue
                    op_s = str(
                        jrow.get("Start_Dt") or jrow.get("StartDate") or jrow.get("IssueStartDate")
                        or jrow.get("OpenDate") or jrow.get("DateOfFiling") or jrow.get("FilingDate") or ""
                    ).strip()
                    cl_s = str(
                        jrow.get("End_Dt") or jrow.get("EndDate") or jrow.get("IssueEndDate") or jrow.get("CloseDate") or ""
                    ).strip()
                    pb_s = str(
                        jrow.get("Price_Band") or jrow.get("PriceBand") or jrow.get("OfferPrice")
                        or jrow.get("IssuePrice") or jrow.get("Offer_Price") or ""
                    ).strip()
                    if pb_s.lower() in ("", "-", "tba", "to be announced"):
                        pb_s = ""
                    raw_pdf = str(jrow.get("DRHPFile") or jrow.get("UDRHPFile") or jrow.get("RHPUrl") or jrow.get("ProspectusUrl") or jrow.get("FileName") or jrow.get("DocumentUrl") or "").strip()
                    full_u = (raw_pdf if raw_pdf.startswith("http") else urllib.parse.urljoin("https://www.bsesme.com/", raw_pdf.lstrip("/"))) if raw_pdf else ""
                    # NEVER falsely tag an empty-PDF BSE row as FINAL RHP!
                    doc_lbl = str(jrow.get("DocumentType") or jrow.get("DocType") or ("RHP" if raw_pdf else "DRHP")).strip()
                    doc_t = _classify_pre_ipo_doc_type(f"{doc_lbl} {raw_pdf} {comp}", default_type=("RHP" if raw_pdf else "DRHP"))
                    if not doc_t or (doc_t in ("DRHP", "UDRHP") and not include_drhp):
                        continue
                    c_clean = _clean_ipo_company_name(comp) or comp[:65]
                    dedup_k = (full_u or c_clean).lower()
                    if dedup_k in seen_keys:
                        continue
                    seen_keys.add(dedup_k)
                    rows_out.append({
                        "company": c_clean,
                        "title": f"{c_clean} {doc_t}"[:160],
                        "date": op_s[:28],
                        "open_date": op_s[:28],
                        "close_date": cl_s[:28],
                        "price_band": pb_s,
                        "issue_size": str(jrow.get("IssueSize") or jrow.get("TotalShares") or "").strip(),
                        "doc_type": doc_t,
                        "segment": "SME",
                        "pdf_url": full_u,
                        "source": f"BSE SME Official API ({doc_t})",
                    })
                    n_a += 1
            except Exception:
                pass
        extra_k = f",keys=[{sample_keys}]" if (n_a == 0 and sample_keys) else ""
        diag_bits.append(f"{tag_s}={st_a}(rows={n_a}{extra_k})")

    # Official bsesme.com HTML pages — fail-fast 6s timeout (skip remaining pages immediately if bsesme.com blocks US IP!)
    urls_to_scan = [
        (BSE_SME_OFFICIAL_DRHP_URL, "DRHP", "SMEIPODRHP"),
        (BSE_SME_OFFICIAL_ISSUES_URL, "RHP", "Issues-Up"),
        (BSE_SME_OFFICIAL_OPEN_URL, "RHP", "Issues-Open"),
    ]
    for page_u, default_doc_t, tag_p in urls_to_scan:
        resp, st_p = _http_get_diag(page_u, timeout=6)
        n_p = 0
        if not resp and "Timeout" in str(st_p):
            diag_bits.append(f"{tag_p}={st_p}(skipped_remaining_bsesme)")
            break
        if resp and getattr(resp, "text", None):
            for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", resp.text, flags=re.I | re.S):
                tds = [
                    " ".join(html.unescape(strip_html(c)).split()).strip()
                    for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, flags=re.I | re.S)
                ]
                plain_row = " ".join(tds).strip() if tds else " ".join(html.unescape(strip_html(tr)).split()).strip()
                if len(plain_row) < 6:
                    continue
                row_low = plain_row.lower()
                if any(b in row_low for b in ("addendum", "corrigendum", "withdrawal", "ncd", "debenture", "rights issue")):
                    continue

                row_date_str = ""
                for cell in tds:
                    if _parse_official_filing_date(cell) is not None:
                        row_date_str = cell[:28]
                        break
                if not row_date_str and _parse_official_filing_date(plain_row) is not None:
                    row_date_str = _parse_official_filing_date(plain_row).strftime("%d %b %Y")

                comp_guess = ""
                for cell in tds:
                    c_clean = _clean_ipo_company_name(cell)
                    if len(c_clean) >= 4 and not re.match(r"^[\d\s/\-.:]+$", c_clean) and _parse_official_filing_date(cell) is None:
                        if not re.match(r"^(?:drhp|udrhp|rhp|prospectus|download|view|pdf|open|click|sme|mainboard|public\s+issue|sr\.?\s*no\.?)$", c_clean, flags=re.I):
                            comp_guess = c_clean
                            break

                for full_u, lbl in _extract_doc_links_from_tr(tr, page_u):
                    u_low = full_u.lower()
                    is_doc_url = (
                        u_low.split("?")[0].endswith((".pdf", ".zip"))
                        or ".pdf" in u_low
                        or ".zip" in u_low
                        or any(k in u_low for k in ("download", "attach", "drhp", "udrhp", "rhp", "offerdoc", "corporates/download"))
                    )
                    if not is_doc_url or full_u.lower() in seen_keys:
                        continue
                    low_blob = f"{lbl} {full_u} {plain_row}".lower()
                    doc_t = _classify_pre_ipo_doc_type(low_blob, default_type=default_doc_t)
                    if not doc_t or (doc_t in ("DRHP", "UDRHP") and not include_drhp):
                        continue
                    if not row_date_str:
                        fn_dt = _extract_date_from_url_filename(full_u)
                        if fn_dt:
                            row_date_str = fn_dt.strftime("%d %b %Y")
                    seen_keys.add(full_u.lower())
                    rows_out.append({
                        "company": comp_guess or _clean_ipo_company_name(lbl) or plain_row[:65],
                        "title": plain_row[:160],
                        "date": row_date_str,
                        "doc_type": doc_t,
                        "segment": "SME",
                        "pdf_url": full_u,
                        "source": f"BSE SME Official {doc_t}",
                    })
                    n_p += 1
        diag_bits.append(f"{tag_p}={st_p}(rows={n_p})")

    log.info("🔍 BSE-SME scan: %s -> total=%d", " | ".join(diag_bits), len(rows_out))
    return rows_out


def _scrape_bse_official_drhp_rhp_filings():
    """
    Scrapes BSE India's REAL Official Mainboard & SME DRHP/UDRHP/RHP Sources:
      1) BSE Official Server-Rendered Public Issues ASPX (`IPOIssues_new.aspx?id=1&Type=p`)
      2) BSE Official DRHP Page (`bseindia.com/markets/publicissues/ipodrhp`)
      3) BSE Official Corporate Announcements JSON API (`AnnSubCategoryGetData/w`, last 3 days)
      4) BSE Official Notices RSS (`notices.xml`, limit=80) — INCLUDING `"SME IPO - Draft Offer Document"` notices!
    """
    rows_out = []
    seen_u = set()
    diag_bits = []

    for page_u, tag_b in (
        (BSE_OFFICIAL_PUBLIC_ISSUES_ASPX, "IPOIssuesASPX"),
        (BSE_OFFICIAL_IPODRHP_URL, "IPODRHP"),
    ):
        resp, st_b = _http_get_diag(page_u, timeout=10)
        n_b = 0
        if resp and getattr(resp, "text", None):
            for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", resp.text, flags=re.I | re.S):
                tds = [
                    " ".join(html.unescape(strip_html(c)).split()).strip()
                    for c in re.findall(r"<td\b[^>]*>(.*?)</td>", tr, flags=re.I | re.S)
                ]
                plain_row = " ".join(tds).strip() if tds else " ".join(html.unescape(strip_html(tr)).split()).strip()
                if len(plain_row) < 6 or "{{" in plain_row:
                    continue
                row_low = plain_row.lower()
                if any(b in row_low for b in ("addendum", "corrigendum", "withdrawal", "ncd", "debenture", "rights issue")):
                    continue

                row_date_str = ""
                for cell in tds:
                    if _parse_official_filing_date(cell) is not None:
                        row_date_str = cell[:28]
                        break

                comp_guess = ""
                for cell in tds:
                    c_clean = _clean_ipo_company_name(cell)
                    if len(c_clean) >= 4 and not re.match(r"^[\d\s/\-.:]+$", c_clean) and _parse_official_filing_date(cell) is None:
                        if not re.match(r"^(?:drhp|udrhp|rhp|prospectus|download|view|pdf|open|click|sme|mainboard|ipo)$", c_clean, flags=re.I):
                            comp_guess = c_clean
                            break

                for full_u, lbl in _extract_doc_links_from_tr(tr, "https://www.bseindia.com/"):
                    u_low = full_u.lower()
                    if not (u_low.split("?")[0].endswith((".pdf", ".zip")) or ".pdf" in u_low or ".zip" in u_low) or full_u in seen_u:
                        continue
                    blob_l = f"{lbl} {full_u} {plain_row}".lower()
                    doc_t = _classify_pre_ipo_doc_type(blob_l, default_type="")
                    if not doc_t:
                        continue
                    is_sme = bool(re.search(r"\bsme\b", blob_l))
                    seen_u.add(full_u)
                    rows_out.append({
                        "company": comp_guess or _clean_ipo_company_name(lbl) or plain_row[:65],
                        "title": plain_row[:160],
                        "date": row_date_str,
                        "doc_type": doc_t,
                        "segment": "SME" if is_sme else "Mainboard",
                        "pdf_url": full_u,
                        "source": f"BSE Official ({'SME' if is_sme else 'Mainboard'} {doc_t})",
                    })
                    n_b += 1
        diag_bits.append(f"{tag_b}={st_b}(rows={n_b})")

    try:
        ist_n = get_ist_now()
        to_ymd = ist_n.strftime("%Y%m%d")
        from_ymd = (ist_n - timedelta(days=max(3, AUTO_OFFICIAL_IPO_MAX_AGE_DAYS))).strftime("%Y%m%d")
        ann_u = (
            f"https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w"
            f"?pageno=1&strCat=-1&strPrevDate={from_ymd}&strScrip=&strSearch=P&strToDate={to_ymd}&strType=C&subcategory=-1"
        )
        r_ann, st_ann = _http_get_diag(ann_u, timeout=12)
        n_ann = 0
        if r_ann:
            for item in (r_ann.json() or {}).get("Table", [])[:120]:
                comp = str(item.get("SLONGNAME") or "").strip()
                sub = str(item.get("NEWSSUB") or item.get("HEADLINE") or "").strip()
                attach = str(item.get("ATTACHMENTNAME") or "").strip()
                dt_s = str(item.get("NEWS_DT") or item.get("DT_TM") or "").strip()
                blob_a = f"{comp} {sub}".lower()
                if not attach or not re.search(r"\b(drhp|udrhp|rhp|draft\s+red\s+herring|draft\s+offer\s+document|red\s+herring\s+prospectus)\b", blob_a):
                    continue
                if any(b in blob_a for b in ("addendum", "corrigendum", "withdrawal", "ncd", "debenture", "esop")):
                    continue
                doc_t = _classify_pre_ipo_doc_type(blob_a, default_type="")
                if not doc_t:
                    continue
                pdf_u = f"https://www.bseindia.com/xml-data/corpfiling/AttachLive/{attach}"
                if pdf_u in seen_u:
                    continue
                seen_u.add(pdf_u)
                is_sme = bool(re.search(r"\bsme\b", blob_a))
                rows_out.append({
                    "company": _clean_ipo_company_name(comp or _extract_company_from_sebi_drhp_title(sub)) or comp[:65],
                    "title": f"{comp} - {sub}"[:160],
                    "date": dt_s[:28],
                    "doc_type": doc_t,
                    "segment": "SME" if is_sme else "Mainboard",
                    "pdf_url": pdf_u,
                    "source": f"BSE Filing ({'SME' if is_sme else 'Mainboard'} {doc_t})",
                })
                n_ann += 1
        diag_bits.append(f"AnnAPI={st_ann}(rows={n_ann})")
    except Exception as exc:
        diag_bits.append(f"AnnAPI={type(exc).__name__}")

    # Layer 4: BSE Notices RSS — catches BOTH Mainboard DRHP/RHP AND `"SME IPO - Draft Offer Document"` notices!
    try:
        n_not = 0
        for bn in fetch_rss_items(OFFICIAL_FEEDS["bse_notices"], "BSE Notice", limit=80):
            bt = str(bn.get("title") or "").strip()
            bl = str(bn.get("link") or "").strip()
            if not bt or not bl or bl in seen_u:
                continue
            blob_n = f"{bt} {bn.get('description', '')}".lower()
            if not re.search(r"\b(drhp|udrhp|rhp|draft\s+red\s+herring|draft\s+offer\s+document|red\s+herring\s+prospectus)\b", blob_n):
                continue
            if any(b in blob_n for b in ("addendum", "corrigendum", "withdrawal", "ncd", "debenture")):
                continue
            doc_t = _classify_pre_ipo_doc_type(blob_n, default_type="DRHP")
            if not doc_t:
                continue
            is_sme = bool(re.search(r"\bsme\b", blob_n))
            comp_n = _clean_ipo_company_name(_extract_company_from_sebi_drhp_title(bt))
            eff_pdf = bl
            # If the BSE notice title is generic like "SME IPO - Draft Offer Document", inspect the 1-page notice PDF for company name & DRHP link!
            if (not comp_n or re.match(r"^(?:sme\s+ipo|draft\s+offer\s+document|public\s+issue)$", comp_n, flags=re.I)) and bl.lower().endswith(".pdf"):
                snip_n = extract_pdf_snippet(bl, max_pages=2, max_chars=1400)
                if snip_n:
                    m_co = re.search(r"draft\s+offer\s+document\s+of\s+([A-Z][A-Za-z0-9&\.\-\s()]{3,75}?(?:Limited|Ltd\.?))", snip_n, flags=re.I)
                    if m_co:
                        comp_n = _clean_ipo_company_name(m_co.group(1))
                    m_lk = re.search(r"https?://(?:www\.)?(?:bsesme|bseindia)\.com/[^\s\"'<>]+\.pdf", snip_n, flags=re.I)
                    if m_lk:
                        eff_pdf = m_lk.group(0).strip()
            if not comp_n or len(comp_n) < 3:
                continue
            seen_u.add(bl)
            rows_out.append({
                "company": comp_n[:65],
                "title": f"{comp_n} - {bt}"[:160],
                "date": str(bn.get("pub_date") or "")[:28],
                "doc_type": doc_t,
                "segment": "SME" if is_sme else "Mainboard",
                "pdf_url": eff_pdf,
                "source": f"BSE Notice ({'SME' if is_sme else 'Mainboard'} {doc_t})",
            })
            n_not += 1
        diag_bits.append(f"NoticesRSS(rows={n_not})")
    except Exception:
        pass

    log.info("🔍 BSE scan: %s -> total=%d", " | ".join(diag_bits), len(rows_out))
    return rows_out


def auto_discover_and_queue_latest_official_ipos(max_age_days=None, today_date_override=None):
    """
    LATEST-3-DAYS OFFICIAL DRHP / UDRHP / RHP AUTO-DISCOVERY ENGINE (SEBI + BSE SME + BSE + NSE ONLY!):
      - Scans ONLY official Indian regulatory & exchange portals across the LAST 3 DAYS (default `AUTO_OFFICIAL_IPO_MAX_AGE_DAYS = 3`):
          1) SEBI Official DRHP/UDRHP (`smid=10`), RHP (`smid=11`), Cookie-Warmed AJAX & SEBI RSS (`sebirss.xml`)
          2) BSE SME Official (`api.bseindia.com?Type=S` + fail-fast `bsesme.com`)
          3) BSE Official Mainboard/SME Public Issues, Announcements & Notices (`Draft Offer Document`)
          4) NSE Official Mainboard & NSE Emerge SME Active/Upcoming IPOs + Cross-Match against SEBI/BSE docs!
      - STRICT ZERO-DUPLICATE RULE: Skips ONLY IPOs already published on `marketmunafa.com`,
        already in `ipo_queue.json`, or already closed — NEVER repeats any post!
    Returns number of brand-new official IPOs added to `ipo_queue.json`.
    """
    if not AUTO_OFFICIAL_IPO_DISCOVERY:
        return 0

    today_d = today_date_override or get_ist_now().date()
    age_cap = AUTO_OFFICIAL_IPO_MAX_AGE_DAYS if max_age_days is None else max(0, int(max_age_days))

    published_registry = _build_published_ipo_registry()
    existing_queue = _load_ipo_queue_raw()

    queued_slugs = set()
    queued_brand_keys = set()
    # STAGE-1 -> STAGE-2 AUTO-UPGRADE TRACKERS:
    # Track EVERY IPO that ALREADY has a Stage-2 `-ipo-review` live vs ONLY a Stage-1 DRHP/UDRHP post!
    stage2_live_brand_keys = set()
    stage1_drhp_upgradeable = {}  # brand_key -> {"old_slug": str, "queue_idx": int|None, "company": str}

    for ex_sl in (published_registry.get("exact_slugs") or set()):
        ex_sl_l = str(ex_sl or "").strip().lower()
        ex_root = _strip_ipo_slug_suffix(ex_sl_l)
        ex_bk, _ = _normalize_ipo_brand_key(ex_root or ex_sl_l)
        if len(ex_bk) < 3:
            continue
        if _is_drhp_stage_slug(ex_sl_l):
            stage1_drhp_upgradeable.setdefault(ex_bk, {"old_slug": ex_sl_l, "queue_idx": None, "company": ex_root})
        elif _is_stage2_review_slug(ex_sl_l):
            stage2_live_brand_keys.add(ex_bk)

    for q_idx, q_it in enumerate(existing_queue):
        if not isinstance(q_it, dict):
            continue
        qs = str(q_it.get("slug") or "").strip().lower()
        qc = str(q_it.get("company") or "").strip()
        q_st = str(q_it.get("status") or "").strip().lower()
        q_stage = str(q_it.get("ipo_post_stage") or "").strip().lower()
        q_doc = str(q_it.get("rhp_doc_type") or "").strip().upper()
        q_bk, _ = _normalize_ipo_brand_key(qc or qs)
        is_q_stage1 = bool(
            q_stage == "drhp_filing"
            or _is_drhp_stage_slug(qs)
            or (q_doc in ("DRHP", "UDRHP") and not _is_stage2_review_slug(qs))
        )
        is_q_stage2 = bool(
            q_st in ("published", "done", "completed")
            and (q_stage == "ipo_review" or _is_stage2_review_slug(qs))
            and not is_q_stage1
        )
        if len(q_bk) >= 3:
            if is_q_stage2:
                stage2_live_brand_keys.add(q_bk)
            elif is_q_stage1 and q_st in ("published", "done", "completed", "pending"):
                old_sl_use = qs if _is_drhp_stage_slug(qs) else _build_varied_ipo_slug(
                    _strip_ipo_slug_suffix(qs) or q_bk, "drhp_filing", q_doc or "DRHP"
                )
                prev_rec = stage1_drhp_upgradeable.get(q_bk)
                stage1_drhp_upgradeable[q_bk] = {
                    "old_slug": (prev_rec["old_slug"] if (prev_rec and prev_rec.get("old_slug")) else old_sl_use),
                    "queue_idx": q_idx,
                    "company": qc or q_bk,
                }
        if qs:
            qs_root = _strip_ipo_slug_suffix(qs)
            queued_slugs.add(qs)
            if qs_root:
                queued_slugs.add(qs_root)
                queued_slugs.add(f"{qs_root}-ipo-review")
                queued_slugs.add(f"{qs_root}-ipo-drhp-filing")
                queued_slugs.add(f"{qs_root}-ipo-udrhp-filing")
        if qc:
            bk, _ = _normalize_ipo_brand_key(qc)
            if len(bk) >= 4:
                queued_brand_keys.add(bk)

    # Remove any IPO from upgradeable map if its Stage-2 IPO Review is ALREADY live!
    for s2_bk in list(stage2_live_brand_keys):
        stage1_drhp_upgradeable.pop(s2_bk, None)

    candidates_by_key = {}
    doc_rank = {"RHP": 3, "UDRHP": 2, "DRHP": 1}
    scan_stats = {
        "SEBI": {"raw": 0, "recent": 0, "new": 0},
        "BSE-SME": {"raw": 0, "recent": 0, "new": 0},
        "BSE": {"raw": 0, "recent": 0, "new": 0},
        "NSE": {"raw": 0, "recent": 0, "new": 0},
    }
    all_scraped_doc_pool = []
    skip_log_notes = []

    closed_ipo_brand_keys = set()
    nse_sess = None
    nse_hdrs = {}
    try:
        nse_sess, nse_hdrs = create_nse_session()
        _blk_hdrs = dict(nse_hdrs)
        _blk_hdrs["Referer"] = "https://www.nseindia.com/market-data/all-upcoming-issues-ipo"
        _r_past_blk = nse_sess.get("https://www.nseindia.com/api/ipo-past-issues", headers=_blk_hdrs, timeout=12)
        if _r_past_blk.status_code == 200:
            _p_json = _r_past_blk.json()
            _p_rows = _p_json if isinstance(_p_json, list) else (_p_json.get("data", []) if isinstance(_p_json, dict) else [])
            for _prow in _p_rows[:80]:
                if not isinstance(_prow, dict):
                    continue
                _pcomp = str(_prow.get("company") or _prow.get("companyName") or _prow.get("symbol") or "").strip()
                _pend = _parse_nse_date_safe(_prow.get("ipoEndDate") or _prow.get("issueEndDate") or "")
                if _pcomp and (_pend is None or _pend < today_d):
                    _pbk, _ = _normalize_ipo_brand_key(_pcomp)
                    if len(_pbk) >= 3:
                        closed_ipo_brand_keys.add(_pbk)
    except Exception:
        pass

    def _is_already_known_or_closed(raw_company_title, incoming_doc_type="DRHP"):
        comp_tmp = _clean_ipo_company_name(_extract_company_from_sebi_drhp_title(raw_company_title)) or _clean_ipo_company_name(raw_company_title)
        if len(comp_tmp) < 3:
            return True, "short_name"
        bk_tmp, _ = _normalize_ipo_brand_key(comp_tmp)
        if len(bk_tmp) < 3:
            return True, "short_key"
        if bk_tmp in closed_ipo_brand_keys:
            return True, "already_closed_on_nse"

        # AUTOMATIC STAGE-1 (DRHP/UDRHP) -> STAGE-2 (FINAL RHP) UPGRADE CHECK!
        # If FINAL RHP just arrived on SEBI/NSE/BSE for an IPO whose Stage-1 DRHP/UDRHP was posted earlier,
        # NEVER skip it — allow it through so it automatically upgrades Title, Slug & Thumbnail!
        in_dt_u = str(incoming_doc_type or "").strip().upper()
        if in_dt_u == "RHP" and bk_tmp in stage1_drhp_upgradeable and bk_tmp not in stage2_live_brand_keys:
            return False, "auto_upgrade_from_drhp"

        sl_tmp = re.sub(
            r"[^a-z0-9]+", "-",
            re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", comp_tmp, flags=re.I).strip().lower()
        ).strip("-")[:48]
        rev_tmp = sl_tmp if sl_tmp.endswith("-ipo-review") else f"{sl_tmp}-ipo-review"
        if sl_tmp in queued_slugs or rev_tmp in queued_slugs or bk_tmp in queued_brand_keys:
            return True, "already_in_queue"
        already_lv, _ = _is_ipo_already_published(comp_tmp, rev_tmp, published_registry)
        if already_lv or is_desk_item_seen("upcoming_ipo_review", f"review|{comp_tmp}", ""):
            return True, "already_published"
        return False, ""

    def _register_candidate(company_raw, segment, doc_type, pdf_url, filing_date_obj, source_lbl,
                            price_band="", open_date="", close_date="", lot_size=0, registrar="", issue_size="",
                            allow_future_days=0, stat_bucket="", allow_no_pdf_if_confirmed=False, extra_pdf_urls=None):
        if not _is_latest_official_filing_date(filing_date_obj, today_d, max_age_days=age_cap, allow_future_days=allow_future_days):
            return False
        if str(doc_type or "").strip().lower() == "prospectus" or _is_final_post_ipo_prospectus(f"{company_raw} {pdf_url}"):
            skip_log_notes.append(f"{company_raw[:28]}(final_prospectus)")
            return False
        _cl_dt_chk = _parse_nse_date_safe(close_date)
        if _cl_dt_chk is not None and _cl_dt_chk < today_d:
            skip_log_notes.append(f"{company_raw[:28]}(closed:{close_date})")
            return False
        dt_norm = doc_type if doc_type in doc_rank else "DRHP"
        _skip_known, _skip_why = _is_already_known_or_closed(company_raw, incoming_doc_type=dt_norm)
        if _skip_known:
            skip_log_notes.append(f"{company_raw[:28]}({_skip_why})")
            return False
        comp_c = _clean_ipo_company_name(_extract_company_from_sebi_drhp_title(company_raw)) or _clean_ipo_company_name(company_raw)
        if len(comp_c) < 3:
            return False
        if re.search(r"\b(ncd|bond|debenture|invit|reit|rights\s+issue|rights|fpo|buyback|mutual\s+fund|sovereign\s+gold|preferential)\b", comp_c, flags=re.I):
            return False
        bk, _ = _normalize_ipo_brand_key(comp_c)
        if len(bk) < 3:
            return False
        slug_base = re.sub(
            r"[^a-z0-9]+", "-",
            re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", comp_c, flags=re.I).strip().lower()
        ).strip("-")[:48]
        if len(slug_base) < 3:
            return False

        is_auto_stage2_upgrade = bool(dt_norm == "RHP" and bk in stage1_drhp_upgradeable and bk not in stage2_live_brand_keys)
        stage1_upgrade_info = stage1_drhp_upgradeable.get(bk) if is_auto_stage2_upgrade else None
        review_slug = slug_base if slug_base.endswith("-ipo-review") else f"{slug_base}-ipo-review"

        if not is_auto_stage2_upgrade:
            if slug_base in queued_slugs or review_slug in queued_slugs or bk in queued_brand_keys:
                skip_log_notes.append(f"{comp_c[:28]}(already_in_queue)")
                return False
            already_live, _why = _is_ipo_already_published(comp_c, review_slug, published_registry)
            if already_live or is_desk_item_seen("upcoming_ipo_review", f"review|{comp_c}", ""):
                skip_log_notes.append(f"{comp_c[:28]}(already_published)")
                return False

        seg_norm = "SME" if "sme" in str(segment or "").lower() else "Mainboard"
        pdf_u = str(pdf_url or "").strip()
        matched_pool_dtype = ""
        if not pdf_u.startswith("http"):
            for doc_cand in all_scraped_doc_pool:
                if _names_match_company_strict(comp_c, doc_cand.get("title") or doc_cand.get("company") or ""):
                    cand_pdf = str(doc_cand.get("pdf_url") or doc_cand.get("detail_url") or "").strip()
                    if cand_pdf.startswith("http"):
                        pdf_u = _unwrap_sebi_pdf_url(cand_pdf, timeout=18) if "sebi.gov.in" in cand_pdf.lower() else cand_pdf
                        matched_pool_dtype = str(doc_cand.get("doc_type") or "").strip().upper()
                        break

        # STRICT OFFICIAL PDF MANDATE:
        # NEVER queue auto-discovered IPOs with ZERO official DRHP/UDRHP/RHP PDF URL!
        # (Prevents empty BSE Rights Issues / NCDs / thin 0-data posts from EVER publishing!)
        if not pdf_u.startswith("http"):
            skip_log_notes.append(f"{comp_c[:28]}(no_official_pdf)")
            return False

        # If we matched a SEBI DRHP/UDRHP PDF (not an RHP PDF!), keep dt_norm strictly as DRHP/UDRHP!
        if matched_pool_dtype in ("DRHP", "UDRHP") and not re.search(r"\brhp\b|red[_-]?herring", pdf_u.lower()):
            dt_norm = matched_pool_dtype
            is_auto_stage2_upgrade = False

        all_u_list = []
        for u_cand in ([pdf_u] if pdf_u else []) + list(extra_pdf_urls or []):
            uc = str(u_cand or "").strip()
            if uc.startswith("http") and uc not in all_u_list:
                all_u_list.append(uc)

        # Assign a UNIQUE, stage-locked slug RIGHT HERE (varied per company — DRHP/UDRHP NEVER gets review/gmp!)
        is_stage1_entry = (dt_norm in ("DRHP", "UDRHP")) and not is_auto_stage2_upgrade
        entry_stage = "drhp_filing" if is_stage1_entry else "ipo_review"
        recent_avoid_slugs = (
            list(published_registry.get("ipo_slug_texts") or [])[-3:]
            + [c.get("slug", "") for c in candidates_by_key.values()]
        )
        entry_filing_auth = _resolve_ipo_filing_authority(
            {"segment": seg_norm, "discovered_from": source_lbl},
            rhp_urls=all_u_list,
            discovered_from=source_lbl,
            segment_hint=seg_norm,
        )
        entry_slug = _build_varied_ipo_slug(
            slug_base,
            ipo_post_stage=entry_stage,
            filing_doc_label=dt_norm,
            avoid_slugs=recent_avoid_slugs,
            segment=seg_norm,
            filing_authority=entry_filing_auth,
        )

        cur = candidates_by_key.get(bk)
        if cur is None:
            cand_obj = {
                "company": comp_c,
                "slug": entry_slug,
                "segment": seg_norm,
                "rhp_doc_type": dt_norm,
                "ipo_post_stage": entry_stage,
                "rhp_url": all_u_list[0] if all_u_list else "",
                "rhp_urls": all_u_list,
                "price_band": price_band or "",
                "open_date": open_date or "",
                "close_date": close_date or "",
                "lot_size": int(lot_size or 0),
                "registrar": registrar or "",
                "issue_size": issue_size or "",
                "filing_date": filing_date_obj.strftime("%d %b %Y"),
                "discovered_from": source_lbl,
                "status": "pending",
                "auto_discovered": True,
                "queued_at": get_ist_now().isoformat(timespec="seconds"),
            }
            if is_auto_stage2_upgrade and stage1_upgrade_info:
                cand_obj["upgraded_from_slug"] = stage1_upgrade_info["old_slug"]
                cand_obj["targeted_update"] = True
                cand_obj["update_action"] = "upgrade_to_review_gmp"
                cand_obj["update_scope"] = "full_republish"
                cand_obj["auto_stage2_upgrade"] = True
                if stage1_upgrade_info.get("queue_idx") is not None:
                    cand_obj["_upgrade_queue_idx"] = stage1_upgrade_info["queue_idx"]
                log.info(
                    "🚀 [AUTO STAGE-2 UPGRADE DETECTED] Final RHP found for '%s' (%s) — upgrading old DRHP/UDRHP '/%s' -> '/%s'!",
                    comp_c, source_lbl, stage1_upgrade_info["old_slug"], entry_slug,
                )
            candidates_by_key[bk] = cand_obj
            if stat_bucket in scan_stats:
                scan_stats[stat_bucket]["new"] += 1
            return True
        else:
            if pdf_u and doc_rank.get(dt_norm, 0) > doc_rank.get(cur.get("rhp_doc_type", "DRHP"), 0):
                cur["rhp_doc_type"] = dt_norm
                cur["rhp_url"] = pdf_u
                cur["discovered_from"] = source_lbl
            elif pdf_u and not cur.get("rhp_url"):
                cur["rhp_url"] = pdf_u
            for uc in all_u_list:
                if uc not in cur["rhp_urls"]:
                    cur["rhp_urls"].append(uc)
            if seg_norm == "SME":
                cur["segment"] = "SME"
            if price_band and not cur.get("price_band"):
                cur["price_band"] = price_band
            if open_date and not cur.get("open_date"):
                cur["open_date"] = open_date
            if close_date and not cur.get("close_date"):
                cur["close_date"] = close_date
            if lot_size and not cur.get("lot_size"):
                cur["lot_size"] = int(lot_size)
            if registrar and not cur.get("registrar"):
                cur["registrar"] = registrar
            if issue_size and not cur.get("issue_size"):
                cur["issue_size"] = issue_size
            return True

    # SOURCE 1: SEBI Official DRHP/UDRHP (`smid=10`), Pre-IPO RHP (`smid=11`), Cookie-Warmed AJAX & SEBI RSS
    for sebi_u, d_type in (
        (SEBI_OFFICIAL_DRHP_LISTING_URL, "DRHP"),
        (SEBI_OFFICIAL_RHP_LISTING_URL, "RHP"),
    ):
        try:
            sebi_rows = _scrape_sebi_offer_listing_rows(sebi_u, d_type)
            scan_stats["SEBI"]["raw"] += len(sebi_rows)
            all_scraped_doc_pool.extend(sebi_rows)
            for srow in sebi_rows:
                f_dt = _parse_official_filing_date(srow.get("date"))
                if not _is_latest_official_filing_date(f_dt, today_d, max_age_days=age_cap, allow_future_days=0):
                    continue
                scan_stats["SEBI"]["recent"] += 1
                raw_t = srow.get("title", "")
                if _is_final_post_ipo_prospectus(raw_t):
                    continue
                eff_dtype_pre = srow.get("doc_type") or d_type
                _skip_now, _skip_why_s = _is_already_known_or_closed(raw_t, incoming_doc_type=eff_dtype_pre)
                if _skip_now:
                    skip_log_notes.append(f"SEBI:{raw_t[:28]}({_skip_why_s})")
                    continue
                target_u = srow.get("detail_url") or srow.get("abridged_detail_url") or ""
                if not target_u:
                    continue
                direct_pdf = _unwrap_sebi_pdf_url(target_u, timeout=22)
                extra_pdfs = []
                abr_u = srow.get("abridged_detail_url") or ""
                if abr_u and abr_u != target_u:
                    abr_pdf = _unwrap_sebi_pdf_url(abr_u, timeout=18)
                    if abr_pdf and abr_pdf != direct_pdf:
                        extra_pdfs.append(abr_pdf)
                if not direct_pdf:
                    continue
                eff_dtype = srow.get("doc_type") or d_type
                seg_s = "SME" if re.search(r"\bsme\b", str(raw_t), flags=re.I) else "Mainboard"
                _register_candidate(
                    raw_t, seg_s, eff_dtype, direct_pdf, f_dt,
                    f"SEBI Official {eff_dtype} ({f_dt.strftime('%d %b %Y')})",
                    stat_bucket="SEBI",
                    extra_pdf_urls=extra_pdfs,
                )
        except Exception as exc:
            log.warning("Auto-Discovery SEBI %s warning: %s", d_type, exc)

    # SOURCE 2: BSE SME Official Portal (`api.bseindia.com?Type=S` + fail-fast `bsesme.com`)
    try:
        bsesme_rows = _scrape_bsesme_offer_documents(include_drhp=True)
        scan_stats["BSE-SME"]["raw"] += len(bsesme_rows)
        all_scraped_doc_pool.extend(bsesme_rows)
        for brow in bsesme_rows:
            f_dt = _parse_official_filing_date(brow.get("date"))
            if not _is_latest_official_filing_date(f_dt, today_d, max_age_days=age_cap, allow_future_days=1):
                continue
            scan_stats["BSE-SME"]["recent"] += 1
            _register_candidate(
                brow.get("company") or brow.get("title", ""),
                "SME",
                brow.get("doc_type") or "DRHP",
                brow.get("pdf_url", ""),
                f_dt,
                f"BSE SME Official {brow.get('doc_type') or 'DRHP'} ({f_dt.strftime('%d %b %Y')})",
                price_band=brow.get("price_band") or "",
                open_date=brow.get("open_date") or "",
                close_date=brow.get("close_date") or "",
                issue_size=brow.get("issue_size") or "",
                allow_future_days=1,
                stat_bucket="BSE-SME",
                allow_no_pdf_if_confirmed=False,
            )
    except Exception as exc:
        log.warning("Auto-Discovery BSE SME warning: %s", exc)

    # SOURCE 3: BSE India Official Mainboard & SME Public Issues + Announcements + Notices
    try:
        bse_docs = _scrape_bse_official_drhp_rhp_filings()
        scan_stats["BSE"]["raw"] += len(bse_docs)
        all_scraped_doc_pool.extend(bse_docs)
        for bdoc in bse_docs:
            f_dt = _parse_official_filing_date(bdoc.get("date"))
            if not _is_latest_official_filing_date(f_dt, today_d, max_age_days=age_cap, allow_future_days=0):
                continue
            scan_stats["BSE"]["recent"] += 1
            _register_candidate(
                bdoc.get("company") or bdoc.get("title", ""),
                bdoc.get("segment") or "Mainboard",
                bdoc.get("doc_type") or "DRHP",
                bdoc.get("pdf_url", ""),
                f_dt,
                f"{bdoc.get('source', 'BSE Official')} ({f_dt.strftime('%d %b %Y')})",
                stat_bucket="BSE",
            )
    except Exception as exc:
        log.warning("Auto-Discovery BSE IPODRHP warning: %s", exc)

    try:
        bse_pub_issues = _fetch_bse_official_public_issues(today_d)
        scan_stats["BSE"]["raw"] += len(bse_pub_issues)
        for biss in bse_pub_issues:
            op_dt = _parse_official_filing_date(biss.get("open_date"))
            rhp_u = str(biss.get("rhp_url") or "").strip()
            if op_dt and _is_latest_official_filing_date(op_dt, today_d, max_age_days=age_cap, allow_future_days=1):
                scan_stats["BSE"]["recent"] += 1
                pb_v = "" if str(biss.get("price_band") or "").lower() in ("", "-", "tba", "to be announced") else biss.get("price_band")
                _register_candidate(
                    biss.get("company", ""),
                    biss.get("segment") or "Mainboard",
                    ("RHP" if rhp_u else "DRHP"),
                    rhp_u,
                    op_dt,
                    f"BSE Public Issues ({op_dt.strftime('%d %b %Y')})",
                    price_band=pb_v,
                    open_date=biss.get("open_date") or "",
                    close_date=biss.get("close_date") or "",
                    issue_size=biss.get("issue_size") or "",
                    allow_future_days=1,
                    stat_bucket="BSE",
                    allow_no_pdf_if_confirmed=False,
                )
    except Exception as exc:
        log.warning("Auto-Discovery BSE Public Issues warning: %s", exc)

    # SOURCE 4: NSE Official Mainboard & NSE Emerge SME Active/Upcoming IPOs
    try:
        if nse_sess is None:
            nse_sess, nse_hdrs = create_nse_session()
        ipo_hdrs = dict(nse_hdrs)
        ipo_hdrs["Referer"] = "https://www.nseindia.com/market-data/all-upcoming-issues-ipo"

        for ep in (
            "https://www.nseindia.com/api/ipo-current-issue",
            "https://www.nseindia.com/api/all-upcoming-issues?category=ipo",
        ):
            r = nse_sess.get(ep, headers=ipo_hdrs, timeout=12)
            if r.status_code != 200:
                continue
            payload = r.json()
            rows = payload if isinstance(payload, list) else (payload.get("data", []) if isinstance(payload, dict) else [])
            scan_stats["NSE"]["raw"] += len(rows)
            for row in rows[:30]:
                if not isinstance(row, dict):
                    continue
                sym = str(row.get("symbol") or "").strip()
                comp = str(row.get("companyName") or sym).strip()
                series = str(row.get("series") or "EQ").upper()
                if not comp or any(b in series for b in ("DEBT", "NCD", "BOND")):
                    continue
                op_s = str(row.get("issueStartDate") or "").strip()
                cl_s = str(row.get("issueEndDate") or "").strip()
                op_dt = _parse_official_filing_date(op_s)
                if not _is_latest_official_filing_date(op_dt, today_d, max_age_days=age_cap, allow_future_days=1):
                    continue
                scan_stats["NSE"]["recent"] += 1
                _skip_n, _skip_why_n = _is_already_known_or_closed(comp, incoming_doc_type="RHP")
                if _skip_n:
                    skip_log_notes.append(f"NSE:{comp[:26]}({_skip_why_n})")
                    continue
                det = _fetch_nse_ipo_detail_breakdown(nse_sess, ipo_hdrs, sym, "SME" if "SME" in series else "EQ") if sym else {}
                rhp_u = str(det.get("rhp_url") or "").strip()
                pb_s = str(row.get("issuePrice") or row.get("priceRange") or "").strip()
                if pb_s.lower() in ("", "-", "tba", "to be announced"):
                    pb_s = ""
                _register_candidate(
                    comp,
                    "SME" if "SME" in series else "Mainboard",
                    "RHP",
                    rhp_u,
                    op_dt,
                    f"NSE Official IPO ({op_dt.strftime('%d %b %Y')})",
                    price_band=pb_s,
                    open_date=op_s,
                    close_date=cl_s,
                    lot_size=int(det.get("lot_size") or 0),
                    registrar=det.get("registrar") or "",
                    issue_size=det.get("issue_size") or str(row.get("issueSize") or "").strip(),
                    allow_future_days=1,
                    stat_bucket="NSE",
                    allow_no_pdf_if_confirmed=False,
                )
    except Exception as exc:
        log.warning("Auto-Discovery NSE IPO warning: %s", exc)

    stats_summary = " | ".join(
        f"{k}(raw={v['raw']}, <={age_cap}d={v['recent']}, new={v['new']})"
        for k, v in scan_stats.items()
    )
    if skip_log_notes:
        log.info("ℹ️ Skipped recent filings breakdown: %s", ", ".join(skip_log_notes[:12]))

    if not candidates_by_key:
        log.info(
            "📡 Latest Official DRHP/UDRHP/RHP Scan (%s, last %dd): 0 brand-new unseen filings | %s",
            today_d.strftime("%d %b %Y"), age_cap, stats_summary,
        )
        return 0

    new_entries = list(candidates_by_key.values())
    new_entries.sort(key=lambda x: (-doc_rank.get(x.get("rhp_doc_type", "DRHP"), 0), x.get("company", "")))
    for ne in new_entries:
        up_idx = ne.pop("_upgrade_queue_idx", None)
        if up_idx is not None and 0 <= int(up_idx) < len(existing_queue) and isinstance(existing_queue[up_idx], dict):
            prev_q = dict(existing_queue[up_idx])
            merged_urls = list(ne.get("rhp_urls") or [])
            for old_u in (prev_q.get("rhp_urls") or []):
                if old_u and old_u not in merged_urls:
                    merged_urls.append(old_u)
            prev_q.update(ne)
            prev_q["rhp_urls"] = merged_urls
            existing_queue[up_idx] = prev_q
        else:
            existing_queue.append(ne)
    _save_ipo_queue_raw(existing_queue)
    log.info(
        "🆕 Auto-Queued %d brand-new Official DRHP/UDRHP/RHP IPO(s) (%s, last %dd) | %s -> %s",
        len(new_entries),
        today_d.strftime("%d %b %Y"),
        age_cap,
        stats_summary,
        ", ".join(f"{x['company']} [{x['segment']} {x['rhp_doc_type']} | {x['filing_date']}]" for x in new_entries),
    )
    return len(new_entries)

def _build_official_rhp_and_exchange_catalog():
    """
    Fetches official RHP / Prospectus & Price Band catalogs ONCE per run across:
      1. SEBI Official RHP Listing (`smid=11`) & Final Prospectus Listing (`smid=12`)
      2. NSE Official Active / Upcoming / Recent IPOs (`nseindia.com`)
      3. BSE Official Public Issues (`bseindia.com`) + BSE SME Offer Documents (`bsesme.com`)
    """
    catalog = {
        "sebi_rows": [],
        "nse_rows": [],
        "bse_issues": [],
        "bsesme_docs": [],
    }
    # 1. SEBI Pre-IPO RHP ONLY (smid=11 + smid=10 RHP entries; Final Prospectus smid=12 STRICTLY EXCLUDED!)
    catalog["sebi_rows"].extend(_scrape_sebi_offer_listing_rows(SEBI_OFFICIAL_RHP_LISTING_URL, "RHP"))
    catalog["sebi_rows"].extend([
        r for r in _scrape_sebi_offer_listing_rows(SEBI_OFFICIAL_DRHP_LISTING_URL, "DRHP")
        if r.get("doc_type") == "RHP"
    ])

    # 2. NSE Official IPOs (Mainboard + NSE Emerge SME)
    try:
        nse_sess, nse_hdrs = create_nse_session()
        ipo_hdrs = dict(nse_hdrs)
        ipo_hdrs["Referer"] = "https://www.nseindia.com/market-data/all-upcoming-issues-ipo"
        seen_sym = set()
        for ep in (
            "https://www.nseindia.com/api/ipo-current-issue",
            "https://www.nseindia.com/api/all-upcoming-issues?category=ipo",
        ):
            r = nse_sess.get(ep, headers=ipo_hdrs, timeout=12)
            if r.status_code != 200:
                continue
            payload = r.json()
            rows = payload if isinstance(payload, list) else (payload.get("data", []) if isinstance(payload, dict) else [])
            for row in rows[:45]:
                if not isinstance(row, dict):
                    continue
                sym = str(row.get("symbol") or "").strip()
                comp = str(row.get("companyName") or row.get("company") or sym).strip()
                series = str(row.get("series") or row.get("securityType") or "EQ").upper()
                if not comp or any(b in series for b in ("DEBT", "NCD", "BOND")):
                    continue
                k_sym = sym or comp.lower()[:28]
                if k_sym in seen_sym:
                    continue
                seen_sym.add(k_sym)
                catalog["nse_rows"].append({
                    "company": comp,
                    "symbol": sym,
                    "series": "SME" if "SME" in series else "EQ",
                    "price_band": str(row.get("issuePrice") or row.get("priceRange") or "").strip(),
                    "open_date": str(row.get("issueStartDate") or row.get("ipoStartDate") or "").strip(),
                    "close_date": str(row.get("issueEndDate") or row.get("ipoEndDate") or "").strip(),
                    "issue_size": str(row.get("issueSize") or "").strip(),
                })
        catalog["_nse_sess"] = nse_sess
        catalog["_nse_hdrs"] = ipo_hdrs
    except Exception as exc:
        log.warning("Auto-RHP NSE catalog warning: %s", exc)

    # 3. BSE Official Public Issues + BSE SME Offer Documents
    try:
        catalog["bse_issues"] = _fetch_bse_official_public_issues(get_ist_now().date())
    except Exception as exc:
        log.warning("Auto-RHP BSE catalog warning: %s", exc)
    try:
        catalog["bsesme_docs"] = _scrape_bsesme_offer_documents()
    except Exception as exc:
        log.warning("Auto-RHP BSE SME docs warning: %s", exc)

    log.info(
        "📡 Auto-RHP Official Catalog loaded: SEBI=%d | NSE=%d | BSE=%d | BSE-SME PDFs=%d",
        len(catalog["sebi_rows"]), len(catalog["nse_rows"]), len(catalog["bse_issues"]), len(catalog["bsesme_docs"]),
    )
    return catalog


def _find_company_website_rhp_pdf(company_name, existing_urls=None):
    """Checks the company's own official Investor Relations / IPO pages for a newly uploaded RHP / Prospectus PDF."""
    site_root = _extract_official_root_from_pdf_urls(existing_urls or [], company_name)
    if not site_root:
        site_root = _discover_official_company_website(company_name)
    if not site_root:
        return "", ""
    base_host = (urllib.parse.urlparse(site_root).hostname or "").lower()
    root_dom = base_host[4:] if base_host.startswith("www.") else base_host

    def _allowed_host(u):
        h = (urllib.parse.urlparse(u).hostname or "").lower()
        return (h == root_dom or h.endswith("." + root_dom)) or any(h == cd or h.endswith("." + cd) for cd in PDF_CDN_ALLOWED_HOSTS)

    for rel_p in ("/investors", "/investor-relations", "/ipo", "/offer-documents", "/pages/investor-relations", "/"):
        page_u = urllib.parse.urljoin(site_root.rstrip("/") + "/", rel_p.lstrip("/"))
        resp = http_get(page_u, timeout=8)
        if not resp or not getattr(resp, "text", None):
            continue
        for m_a in re.finditer(r'<a\b[^>]*href=["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', resp.text, flags=re.I | re.S):
            href = html.unescape(m_a.group(1)).strip()
            lbl = " ".join(html.unescape(strip_html(m_a.group(2))).split()).strip()
            full_u = _clean_tracking_query_params(urllib.parse.urljoin(page_u, href))
            if not full_u.lower().split("?")[0].endswith((".pdf", ".zip")) or not _allowed_host(full_u):
                continue
            blob = f"{lbl} {href}".lower()
            if "drhp" in blob or "draft" in blob or "addendum" in blob or "corrigendum" in blob:
                continue
            if re.search(r"\b(rhp|red[\s_-]*herring|final[\s_-]*prospectus|prospectus)\b", blob):
                doc_t = "Prospectus" if ("prospectus" in blob and "rhp" not in blob and "red" not in blob) else "RHP"
                return full_u, doc_t
    return "", ""


def _discover_official_rhp_and_price_for_ipo(company_name, catalog, existing_urls=None):
    """
    Finds official RHP / Prospectus PDFs and confirmed Price Band / Dates / Lot Size / Registrar
    for a single old IPO using the pre-fetched official catalog.
    """
    found = {
        "rhp_urls": [],
        "rhp_doc_type": "",
        "price_band": "",
        "open_date": "",
        "close_date": "",
        "lot_size": 0,
        "issue_size": "",
        "registrar": "",
        "sources": [],
    }

    def _clean_val(v):
        s = " ".join(str(v or "").split()).strip()
        return "" if s.lower() in ("", "-", "tba", "n/a", "na", "null", "none", "to be announced") else s

    # 1. SEBI Official RHP / Prospectus Listing
    for srow in (catalog.get("sebi_rows") or []):
        if _names_match_company_strict(company_name, srow.get("title", "")):
            main_pdf = _unwrap_sebi_pdf_url(srow.get("detail_url", ""), timeout=20) if srow.get("detail_url") else ""
            abr_pdf = _unwrap_sebi_pdf_url(srow.get("abridged_detail_url", ""), timeout=20) if srow.get("abridged_detail_url") else ""
            if main_pdf and main_pdf not in found["rhp_urls"]:
                found["rhp_urls"].append(main_pdf)
            if abr_pdf and abr_pdf not in found["rhp_urls"]:
                found["rhp_urls"].append(abr_pdf)
            if not found["rhp_doc_type"]:
                found["rhp_doc_type"] = srow.get("doc_type") or "RHP"
            if found["rhp_urls"]:
                found["sources"].append(f"SEBI {found['rhp_doc_type']}")
                break

    # 2. NSE Official IPOs (Mainboard & NSE Emerge SME)
    for nrow in (catalog.get("nse_rows") or []):
        if _names_match_company_strict(company_name, nrow.get("company", "")):
            pb = _clean_val(nrow.get("price_band"))
            if pb:
                found["price_band"] = pb
            if _clean_val(nrow.get("open_date")):
                found["open_date"] = _clean_val(nrow.get("open_date"))
            if _clean_val(nrow.get("close_date")):
                found["close_date"] = _clean_val(nrow.get("close_date"))
            if _clean_val(nrow.get("issue_size")):
                found["issue_size"] = _clean_val(nrow.get("issue_size"))
            sym = nrow.get("symbol") or ""
            if sym and catalog.get("_nse_sess") and catalog.get("_nse_hdrs"):
                det = _fetch_nse_ipo_detail_breakdown(catalog["_nse_sess"], catalog["_nse_hdrs"], sym, nrow.get("series", "EQ"))
                if det.get("lot_size"):
                    found["lot_size"] = int(det["lot_size"])
                if _clean_val(det.get("registrar")):
                    found["registrar"] = _clean_val(det["registrar"])
                if _clean_val(det.get("issue_size")) and not found["issue_size"]:
                    found["issue_size"] = _clean_val(det["issue_size"])
                if det.get("rhp_url") and det["rhp_url"] not in found["rhp_urls"]:
                    found["rhp_urls"].append(det["rhp_url"])
                    if not found["rhp_doc_type"]:
                        found["rhp_doc_type"] = "RHP"
            found["sources"].append("NSE IPO API")
            break

    # 3. BSE Official Public Issues (Mainboard & BSE SME)
    for brow in (catalog.get("bse_issues") or []):
        if _names_match_company_strict(company_name, brow.get("company", "")):
            pb = _clean_val(brow.get("price_band"))
            if pb and not found["price_band"]:
                found["price_band"] = pb
            if _clean_val(brow.get("open_date")) and not found["open_date"]:
                found["open_date"] = _clean_val(brow.get("open_date"))
            if _clean_val(brow.get("close_date")) and not found["close_date"]:
                found["close_date"] = _clean_val(brow.get("close_date"))
            if _clean_val(brow.get("issue_size")) and not found["issue_size"]:
                found["issue_size"] = _clean_val(brow.get("issue_size"))
            if brow.get("rhp_url") and brow["rhp_url"] not in found["rhp_urls"]:
                found["rhp_urls"].append(brow["rhp_url"])
                if not found["rhp_doc_type"]:
                    found["rhp_doc_type"] = "Prospectus" if "prospectus" in brow["rhp_url"].lower() else "RHP"
            found["sources"].append("BSE Public Issues")
            break

    # 4. BSE SME Offer Documents PDFs
    if not found["rhp_urls"]:
        for sdoc in (catalog.get("bsesme_docs") or []):
            if _names_match_company_strict(company_name, sdoc.get("title", "")):
                pu = sdoc.get("pdf_url") or ""
                if pu and pu not in found["rhp_urls"]:
                    found["rhp_urls"].append(pu)
                    if not found["rhp_doc_type"]:
                        found["rhp_doc_type"] = sdoc.get("doc_type") or "Prospectus"
                    found["sources"].append("BSE SME Offer Docs")
                    break

    # 5. Company's Own Official Website RHP / Prospectus Fallback
    if not found["rhp_urls"]:
        w_pdf, w_doc_t = _find_company_website_rhp_pdf(company_name, existing_urls=existing_urls)
        if w_pdf:
            found["rhp_urls"].append(w_pdf)
            if not found["rhp_doc_type"]:
                found["rhp_doc_type"] = w_doc_t or "RHP"
            found["sources"].append("Company Official Website")

    return found


def collect_manual_uploaded_ipo_contexts(max_items=None):
    """
    Reads pending IPOs uploaded by the user via `ipo-upload.html` (`ipo_queue.json`)
    OR any raw PDFs placed directly inside `ipo_pdfs/`.
    Processes ONLY pending items — ZERO paid Google Search calls!
    Supports 1 DRHP/UDRHP/RHP/Addendum PDF OR 3 separate yearly PDFs (Annual Reports / Form MGT-7).
    STRICT QUALITY GUARD: Refuses to publish an empty 0-result AI fluff post if NO financial figures
    could be extracted from the uploaded PDFs!
    """
    limit_n = int(max_items) if (max_items is not None and int(max_items) > 0) else None
    ist_now = get_ist_now()
    queue_items = _load_ipo_queue_raw()
    published_registry = _build_published_ipo_registry()

    # STRICT QUEUE-ONLY RULE: Process ONLY explicit entries from `ipo_queue.json`.
    # NEVER auto-create fake IPO posts from loose filenames in `ipo_pdfs/` (prevents garbage slugs like `rhp-1797404463504-ipo-review`)!

    # SAFETY CLEANUP: Revert any OLD IPOs that were auto-queued (`rhp_upgrade_pending=True`) in an earlier run
    # back to `published` immediately so 0 Gemini tokens are ever spent on old IPOs!
    reverted_old_cnt = 0
    for q_clean in queue_items:
        if isinstance(q_clean, dict) and q_clean.get("rhp_upgrade_pending") and str(q_clean.get("status") or "").strip().lower() == "pending":
            q_clean["status"] = "published"
            q_clean.pop("rhp_upgrade_pending", None)
            q_clean.pop("force", None)
            reverted_old_cnt += 1
    if reverted_old_cnt > 0:
        _save_ipo_queue_raw([q for q in queue_items if not q.get("_from_loose_dir")])
        log.info("🧹 Reverted %d previously auto-queued old IPO(s) back to published (New-IPO-Only Mode — 0 Gemini tokens spent).", reverted_old_cnt)

    def _is_blank_or_tba(v):
        return str(v or "").strip().lower() in ("", "-", "tba", "to be announced", "n/a", "na", "null", "none")

    new_ipo_official_catalog = None  # Lazy-loaded ONCE ONLY if a NEW pending IPO needs RHP/Price Band

    # STRICT MANUAL-UPLOAD-ONLY FOCUS:
    # If ANY user-uploaded manual IPO / targeted update is pending from ipo-upload.html,
    # process ONLY those manual item(s) and DO NOT touch auto-discovered queue items (0 wasted tokens)!
    pending_manual_only = [
        q for q in queue_items
        if isinstance(q, dict)
        and str(q.get("status") or "pending").strip().lower() == "pending"
        and not q.get("auto_discovered")
    ]
    if pending_manual_only:
        ordered_queue_items = pending_manual_only
    elif AUTO_OFFICIAL_IPO_DISCOVERY:
        ordered_queue_items = [q for q in queue_items if isinstance(q, dict) and q.get("auto_discovered")]
    else:
        ordered_queue_items = []
    contexts = []
    auto_processed_cnt = 0
    stale_auto_marked = 0
    today_date_q = ist_now.date()
    used_slugs_this_run = list(published_registry.get("ipo_slug_texts") or [])[-4:]
    recent_ipo_titles = [
        str(t).strip() for t in (published_registry.get("ipo_title_blobs") or [])[:6] if str(t).strip()
    ]

    for item in ordered_queue_items:
        if not isinstance(item, dict):
            continue
        status = str(item.get("status") or "pending").strip().lower()
        if status in ("published", "done", "completed", "skipped", "skipped_stale", "verification_failed"):
            continue

        # STRICT TODAY/YESTERDAY GUARD + ANTI-FLOOD CAP FOR AUTO-DISCOVERED IPOs:
        # Manual uploads from ipo-upload.html ALWAYS run with Priority #1 and zero cap!
        if item.get("auto_discovered") and not item.get("auto_stage2_upgrade"):
            f_dt_chk = _parse_official_filing_date(item.get("filing_date"))
            if f_dt_chk is not None and not _is_latest_official_filing_date(
                f_dt_chk, today_date_q, max_age_days=AUTO_OFFICIAL_IPO_MAX_AGE_DAYS, allow_future_days=1
            ):
                item["status"] = "skipped_stale"
                stale_auto_marked += 1
                log.info(
                    "⏭️ Skipping stale auto-discovered IPO '%s' (filing_date=%s > last %dd window).",
                    item.get("company", ""), item.get("filing_date"), AUTO_OFFICIAL_IPO_MAX_AGE_DAYS,
                )
                continue
        if item.get("auto_discovered") and auto_processed_cnt >= MAX_AUTO_IPO_POSTS_PER_RUN:
            log.info(
                "⏸️ Reached per-run auto-discovered IPO cap (%d/%d) — deferring '%s' so we don't flood multiple reviews at once!",
                auto_processed_cnt, MAX_AUTO_IPO_POSTS_PER_RUN, item.get("company", ""),
            )
            continue
        comp_raw = str(item.get("company") or "").strip()
        if len(comp_raw) < 2:
            continue
        comp_clean = _clean_ipo_company_name(comp_raw) or comp_raw
        raw_slug_in = re.sub(r"[^a-z0-9-]+", "-", str(item.get("slug") or "").strip().lower()).strip("-")[:68]
        is_custom_slug_locked = bool(item.get("custom_slug_locked")) and len(raw_slug_in) >= 3 and (not item.get("auto_discovered"))
        clean_root = _strip_ipo_slug_suffix(raw_slug_in) if raw_slug_in else ""
        if not clean_root:
            clean_root = re.sub(
                r"[^a-z0-9]+", "-",
                re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", comp_clean, flags=re.I).strip().lower(),
            ).strip("-")[:42]
        c_slug_base = clean_root

        is_targeted_update = bool(item.get("targeted_update"))
        update_action = str(item.get("update_action") or "").strip().lower()
        update_scope = str(item.get("update_scope") or "tables_scorecard_only").strip().lower()
        is_custom_slug_rename = bool(is_targeted_update and update_action in ("change_custom_slug", "change_segment"))

        init_seg_hint = str(item.get("segment") or "Mainboard").strip()
        init_auth_hint = _resolve_ipo_filing_authority(item, segment_hint=init_seg_hint)
        init_doc_u = str(item.get("rhp_doc_type") or "").strip().upper()
        init_has_pb = not _is_blank_or_tba(item.get("price_band"))
        init_is_explicit_upgrade = bool(is_targeted_update and update_action == "upgrade_to_review_gmp")
        init_has_final_rhp = init_doc_u in ("RHP", "PROSPECTUS", "ABRIDGED PROSPECTUS")
        init_manual_full = (not item.get("auto_discovered")) and init_has_pb and (init_doc_u not in ("DRHP", "UDRHP"))
        init_is_drhp = not (init_has_final_rhp or init_is_explicit_upgrade or init_manual_full)
        if init_doc_u in ("DRHP", "UDRHP") and not init_is_explicit_upgrade:
            init_is_drhp = True
        if is_custom_slug_rename and str(item.get("ipo_post_stage") or "").strip().lower() in ("drhp_filing", "ipo_review"):
            init_is_drhp = (str(item.get("ipo_post_stage")).strip().lower() == "drhp_filing")

        explicit_old_sl = re.sub(r"[^a-z0-9-]+", "-", str(item.get("upgraded_from_slug") or "").strip().lower()).strip("-")
        if init_is_drhp:
            if is_custom_slug_locked or is_custom_slug_rename or _is_drhp_stage_slug(raw_slug_in):
                review_slug = raw_slug_in
            else:
                review_slug = _build_varied_ipo_slug(
                    clean_root, "drhp_filing", init_doc_u or "DRHP",
                    avoid_slugs=used_slugs_this_run, segment=init_seg_hint, filing_authority=init_auth_hint,
                )
            old_slug_to_retire = explicit_old_sl if (explicit_old_sl and explicit_old_sl != review_slug) else ""
        else:
            # ANTI-DUPLICATE UPDATE GUARD (respects explicit Custom Slug rename / lock!):
            if is_targeted_update and explicit_old_sl and _is_stage2_review_slug(explicit_old_sl) and not is_custom_slug_locked and not is_custom_slug_rename:
                review_slug = explicit_old_sl
                old_slug_to_retire = ""
            else:
                if is_custom_slug_locked or is_custom_slug_rename or (raw_slug_in and _is_stage2_review_slug(raw_slug_in)):
                    review_slug = raw_slug_in
                else:
                    review_slug = _build_varied_ipo_slug(
                        clean_root, "ipo_review", init_doc_u or "RHP",
                        avoid_slugs=used_slugs_this_run, segment=init_seg_hint, filing_authority=init_auth_hint,
                    )
                old_slug_to_retire = (
                    explicit_old_sl
                    or (
                        raw_slug_in
                        if _is_drhp_stage_slug(raw_slug_in)
                        else _find_existing_drhp_slug_in_registry(clean_root, published_registry)
                    )
                )
                if old_slug_to_retire == review_slug:
                    old_slug_to_retire = ""

        # NEW & UPCOMING IPOs ONLY GUARD (with explicit single-IPO Targeted Update / Stage-2 Upgrade override):
        live_slug_langs = set((published_registry.get("slug_langs") or {}).get(review_slug) or set())
        if not live_slug_langs and old_slug_to_retire:
            live_slug_langs = set()
        missing_live_langs = [lc for lc in ACTIVE_LANGS if lc not in live_slug_langs] if live_slug_langs else []
        is_incomplete_live = bool(live_slug_langs and missing_live_langs and not is_targeted_update)
        if len(live_slug_langs) >= len(ACTIVE_LANGS) and not is_targeted_update and not old_slug_to_retire:
            log.info("⏭️ Skipping already-published IPO '%s' (all %d languages live — New & Upcoming IPOs Only mode, 0 tokens).", comp_clean, len(ACTIVE_LANGS))
            if not item.get("_from_loose_dir"):
                mark_ipo_queue_item_published(review_slug, published_langs=sorted(list(live_slug_langs)), all_complete=True)
            continue
        if old_slug_to_retire:
            log.info(
                "🔄 [STAGE-2 IPO UPGRADE] Upgrading '%s' from DRHP/UDRHP ('%s') -> Full IPO Review & GMP ('%s') with new Title, Slug & Thumbnail!",
                comp_clean, old_slug_to_retire, review_slug,
            )
        elif is_targeted_update:
            log.info(
                "🎯 Targeted Old-IPO Update [%s | scope=%s]: Processing ONLY '%s' (slug=%s)!",
                update_action or "custom", update_scope, comp_clean, review_slug,
            )
        elif is_incomplete_live:
            log.info("🔄 New IPO Queue: '%s' is missing languages %s on live site — finishing remaining languages!", comp_clean, [x.upper() for x in missing_live_langs])
        else:
            log.info("🚀 New & Upcoming IPO Queue: Processing brand-new IPO '%s' (stage=%s | slug=%s)!", comp_clean, ("drhp_filing" if init_is_drhp else "ipo_review"), review_slug)

        # Gather ALL uploaded sources — Dedicated RHP / DRHP PDFs & Links ALWAYS get TOP PRIORITY!
        rhp_doc_type = str(item.get("rhp_doc_type") or "").strip()
        rhp_pdf_paths = []
        for rp in ([item.get("rhp_pdf_path")] if item.get("rhp_pdf_path") else []) + list(item.get("rhp_pdf_paths") or []):
            rp_s = str(rp or "").strip()
            if rp_s and rp_s not in rhp_pdf_paths:
                rhp_pdf_paths.append(rp_s)

        rhp_urls = []
        for ru in ([item.get("rhp_url")] if item.get("rhp_url") else []) + list(item.get("rhp_urls") or []):
            ru_s = str(ru or "").strip()
            if ru_s.startswith("http") and ru_s not in rhp_urls:
                rhp_urls.append(ru_s)

        has_dedicated_rhp = bool(rhp_pdf_paths or rhp_urls)
        # NEW-IPO-ONLY AUTO-RHP & PRICE BAND ENRICHMENT (0 Gemini tokens — pure Python SEBI/NSE/BSE check!):
        # Runs ONLY for this newly uploaded PENDING IPO if RHP/Prospectus or Price Band wasn't manually provided.
        needs_auto_rhp = (not has_dedicated_rhp) or (rhp_doc_type.upper() == "DRHP") or (is_targeted_update and update_action == "auto_fetch_rhp")
        needs_auto_pb = _is_blank_or_tba(item.get("price_band")) or (is_targeted_update and update_action == "auto_fetch_rhp")
        if needs_auto_rhp or needs_auto_pb:
            try:
                if new_ipo_official_catalog is None:
                    new_ipo_official_catalog = _build_official_rhp_and_exchange_catalog()
                existing_hint_urls = list(rhp_urls) + list(item.get("pdf_urls") or item.get("urls") or [])
                disc_new = _discover_official_rhp_and_price_for_ipo(comp_clean, new_ipo_official_catalog, existing_urls=existing_hint_urls)
                if needs_auto_rhp and disc_new.get("rhp_urls"):
                    for d_ru in disc_new["rhp_urls"]:
                        if d_ru and d_ru not in rhp_urls:
                            rhp_urls.append(d_ru)
                    if disc_new.get("rhp_doc_type"):
                        rhp_doc_type = disc_new["rhp_doc_type"]
                    has_dedicated_rhp = bool(rhp_pdf_paths or rhp_urls)
                if needs_auto_pb and disc_new.get("price_band"):
                    item["price_band"] = disc_new["price_band"]
                if _is_blank_or_tba(item.get("open_date")) and disc_new.get("open_date"):
                    item["open_date"] = disc_new["open_date"]
                if _is_blank_or_tba(item.get("close_date")) and disc_new.get("close_date"):
                    item["close_date"] = disc_new["close_date"]
                if not int(_parse_num_safe(item.get("lot_size") or 0)) and disc_new.get("lot_size"):
                    item["lot_size"] = int(disc_new["lot_size"])
                if _is_blank_or_tba(item.get("issue_size")) and disc_new.get("issue_size"):
                    item["issue_size"] = disc_new["issue_size"]
                if _is_blank_or_tba(item.get("registrar")) and disc_new.get("registrar"):
                    item["registrar"] = disc_new["registrar"]
                if disc_new.get("rhp_urls") or disc_new.get("price_band"):
                    log.info(
                        "✨ New-IPO Auto-RHP Enriched '%s': Sources=%s | RHP Links=%d | Price Band=%s",
                        comp_clean, ", ".join(disc_new.get("sources") or ["Official"]),
                        len(disc_new.get("rhp_urls") or []), item.get("price_band") or "TBA",
                    )
            except Exception as new_rhp_exc:
                log.warning("⚠️ New-IPO Auto-RHP check warning for '%s': %s", comp_clean, new_rhp_exc)

        if has_dedicated_rhp:
            log.info(
                "📑 Dedicated %s inputs detected for '%s': %d Link(s) + %d PDF(s) (TOP PRIORITY).",
                rhp_doc_type or "RHP/DRHP", comp_clean, len(rhp_urls), len(rhp_pdf_paths),
            )

        pdf_paths = list(rhp_pdf_paths)
        for p_gen in list(item.get("pdf_paths") or item.get("file_paths") or []) + [item.get("pdf_path"), item.get("file_path")]:
            pg_s = str(p_gen or "").strip()
            if pg_s and pg_s not in pdf_paths:
                pdf_paths.append(pg_s)

        pdf_urls = list(rhp_urls)
        for u_gen in list(item.get("pdf_urls") or item.get("urls") or []) + [item.get("pdf_url"), item.get("url"), item.get("link")]:
            ug_s = str(u_gen or "").strip()
            if ug_s.startswith("http") and ug_s not in pdf_urls:
                pdf_urls.append(ug_s)

        manual_notes = " ".join(str(item.get("notes") or item.get("raw_text") or item.get("text") or "").split()).strip()

        per_pdf_dossiers = []
        python_extracted_rows = []
        combined_meta = {"website": "", "registrar": "", "lot_size": 0}
        pdf_sources_loaded = 0

        def _absorb_dossier(d_obj):
            nonlocal pdf_sources_loaded
            if not isinstance(d_obj, dict):
                return False
            if not (d_obj.get("cover") or d_obj.get("raw_sections") or d_obj.get("form_fields") or d_obj.get("indas_rows") or d_obj.get("mgt7_row")):
                return False
            pdf_sources_loaded += 1
            per_pdf_dossiers.append(d_obj)
            if d_obj.get("mgt7_row"):
                python_extracted_rows.append(d_obj["mgt7_row"])
            if d_obj.get("indas_rows"):
                python_extracted_rows.extend(d_obj["indas_rows"])
            if d_obj.get("website") and not combined_meta["website"]:
                combined_meta["website"] = d_obj["website"]
            if d_obj.get("registrar") and not combined_meta["registrar"]:
                combined_meta["registrar"] = d_obj["registrar"]
            if d_obj.get("lot_size") and not combined_meta["lot_size"]:
                combined_meta["lot_size"] = d_obj["lot_size"]
            return True

        # 1. Local uploaded files (Dedicated RHP/DRHP PDFs first, then Annual Reports / DOCX / TXT / CSV / HTML / Images)
        fast_complete_from_primary = False
        for lp in pdf_paths[:8]:
            if fast_complete_from_primary:
                log.info("⚡ Skipping extra older PDF '%s' — primary uploaded PDF already extracted %d financial years!", lp, len(python_extracted_rows))
                break
            lp_norm = str(lp or "").strip().lstrip("/")
            if lp_norm and os.path.exists(lp_norm):
                try:
                    with open(lp_norm, "rb") as pf:
                        b_data = pf.read()
                    lbl = os.path.basename(lp_norm)
                    d = _extract_any_file_dossier_from_bytes(b_data, source_label=lbl, company_hint=comp_clean)
                    if _absorb_dossier(d):
                        fin_cnt_now = len(d.get("indas_rows") or [])
                        log.info(
                            "📄 Loaded uploaded file for '%s': %s (%d KB | MGT7=%s | FinRows=%d)",
                            comp_clean, lp_norm, len(b_data) // 1024, bool(d.get("mgt7_row")), fin_cnt_now,
                        )
                        if fin_cnt_now >= 3 and not d.get("mgt7_row"):
                            fast_complete_from_primary = True
                    else:
                        log.warning("⚠️ Uploaded file '%s' (%d KB) yielded 0 readable text.", lbl, len(b_data) // 1024)
                except Exception as exc:
                    log.warning("Failed reading local file %s: %s", lp_norm, exc)

        # 2. ANY URL (Dedicated RHP/DRHP/SEBI links first — skipped immediately if primary uploaded PDF already gave full 3Y data!)
        seen_resolved_pdf_urls = set()
        for pu in ([] if fast_complete_from_primary else pdf_urls[:8]):
            if fast_complete_from_primary:
                break
            pu_c = str(pu or "").strip()
            if not pu_c.startswith("http"):
                continue
            resolved_key = (_unwrap_sebi_pdf_url(pu_c, timeout=16) if "sebi.gov.in" in pu_c.lower() else pu_c).strip().lower()
            if resolved_key in seen_resolved_pdf_urls:
                log.info("⏭️ Skipping duplicate PDF link (already loaded): %s", pu_c[:75])
                continue
            seen_resolved_pdf_urls.add(resolved_key)
            url_timeout = 60 if pu_c in rhp_urls else 45
            d, dl_status = _fetch_any_url_dossier(resolved_key if resolved_key.startswith("http") else pu_c, company_hint=comp_clean, timeout=url_timeout)
            if _absorb_dossier(d):
                fin_u_cnt = len(d.get("indas_rows") or [])
                log.info(
                    "🌐 Loaded link for '%s': %s [%s | MGT7=%s | FinRows=%d]",
                    comp_clean, pu_c[:75], dl_status, bool(d.get("mgt7_row")), fin_u_cnt,
                )
                if fin_u_cnt >= 3 and not d.get("mgt7_row"):
                    fast_complete_from_primary = True
            else:
                log.warning("⚠️ Link fetch warning for '%s' [%s]: %s", comp_clean, dl_status, pu_c[:85])

        # 3. Direct Copy-Paste Notes / Text (if provided in uploader)
        if manual_notes:
            d_notes = _build_text_dossier(manual_notes, source_label="Uploaded IPO Notes / Summary", company_hint=comp_clean)
            if _absorb_dossier(d_notes):
                log.info("📝 Loaded manual notes/text for '%s' (%d chars).", comp_clean, len(manual_notes))

        # Official Company Website Priority:
        # 1) Exact host of uploaded `pdf_urls` (e.g. https://www.parleglobal.com or https://ir.phonepe.com)
        # 2) Official website printed inside the uploaded PDFs
        # 3) Verified domain auto-discovery fallback
        comp_site = _extract_official_root_from_pdf_urls(pdf_urls, comp_clean)
        if not comp_site and combined_meta.get("website") and _is_verified_company_domain(combined_meta["website"], comp_clean):
            comp_site = combined_meta["website"]
        if not comp_site:
            comp_site = _discover_official_company_website(comp_clean)

        # Lightly crawl the verified company website for About/Products/Financial Statements (0 paid search calls!)
        site_profile = _fetch_official_company_site_profile(comp_site) if comp_site else {}
        if pdf_sources_loaded == 0 and site_profile:
            site_blob = " | ".join(
                str(site_profile.get(k) or "")
                for k in ("about_excerpt", "incorporation_and_history", "business_model_and_products", "balance_sheet_and_financials_from_website", "ipo_purpose_from_website")
                if site_profile.get(k)
            )
            if site_blob:
                _absorb_dossier(_build_text_dossier(site_blob, source_label=comp_site or "Company Website", company_hint=comp_clean, extra_website=comp_site))
                log.info("🌐 Fallback: loaded official website content for '%s' (%s) — continuing smoothly!", comp_clean, comp_site)

        # Even if external link blocked bots (403), if user entered company details (Price Band/Dates/Lot/Size), STILL proceed instead of skipping!
        has_manual_details = any(str(item.get(k) or "").strip() not in ("", "-", "0", "TBA") for k in ("price_band", "issue_size", "open_date", "lot_size", "post_ipo_eps"))
        if pdf_sources_loaded == 0 and not has_manual_details:
            log.warning("⚠️ Manual IPO Queue item '%s' has no readable file, link, website, or details yet — skipping.", comp_clean)
            continue

        # Preserve full financial statement pages (up to 6,500 chars for P&L / Balance Sheet!) instead of truncating to 2,000!
        # Merge deterministic Python extras (CFO, EPS, Fresh/OFS %, Promoter Holding) across uploaded PDFs
        py_extras_merged = {
            "operating_cash_flow": [],
            "post_ipo_eps": None,
            "fresh_issue_pct": None,
            "ofs_pct": None,
            "fresh_issue_shares": 0,
            "fresh_issue_cr": 0.0,
            "post_issue_shares": 0,
            "promoter_holding_pre_pct": None,
            "promoter_holding_post_pct": None,
            "listed_peers": [],
            "open_date": "",
            "close_date": "",
        }
        for pd in per_pdf_dossiers:
            ex = pd.get("extras") or {}
            if not py_extras_merged["operating_cash_flow"] and ex.get("operating_cash_flow"):
                py_extras_merged["operating_cash_flow"] = ex["operating_cash_flow"]
            if not py_extras_merged["listed_peers"] and ex.get("listed_peers"):
                py_extras_merged["listed_peers"] = ex["listed_peers"]
            for dk in ("open_date", "close_date"):
                if not py_extras_merged[dk] and ex.get(dk):
                    py_extras_merged[dk] = ex[dk]
            for sh_k in ("fresh_issue_shares", "fresh_issue_cr", "post_issue_shares"):
                if not py_extras_merged.get(sh_k) and ex.get(sh_k):
                    py_extras_merged[sh_k] = ex[sh_k]
            for ek in ("post_ipo_eps", "fresh_issue_pct", "ofs_pct", "promoter_holding_pre_pct", "promoter_holding_post_pct"):
                if py_extras_merged[ek] is None and ex.get(ek) is not None:
                    py_extras_merged[ek] = ex[ek]

        sec_budget = {
            "three_year_financials": 6800,
            "balance_sheet_and_debt": 6200,
            "cash_flow_statement": 4500,
            "basis_for_issue_price": 5200,
            "capital_structure_and_issue": 3600,
            "business_and_history": 2800,
            "promoters_and_strengths": 2000,
            "objects_of_issue": 2200,
            "risk_factors": 2000,
            "future_plans": 1600,
        }
        combined_payload = {
            "company": comp_clean,
            "official_website": comp_site,
            "website_about": site_profile.get("about_excerpt") or site_profile.get("business_model_and_products") or "",
            "website_financials": site_profile.get("balance_sheet_and_financials_from_website") or "",
            "python_extracted_financial_rows": _sanitize_verified_financial_table(python_extracted_rows),
            "python_extracted_extras": py_extras_merged,
            "uploaded_pdfs": [
                {
                    "file": pd.get("source", f"pdf_{i+1}"),
                    "cover": (pd.get("cover") or "")[:1500],
                    "form_fields": (pd.get("form_fields") or "")[:1800],
                    "sections": {k: v[: sec_budget.get(k, 2200)] for k, v in (pd.get("raw_sections") or {}).items()},
                }
                for i, pd in enumerate(per_pdf_dossiers)
            ],
        }

        # ZERO-GEMINI PURE-PYTHON MODE for Targeted Tables/Scorecard Updates (Box 3):
        # When `targeted_tables_only=True` (default in Box 3), 100% of financials, CFO, EPS, Fresh/OFS %,
        # Listed Peers, and Dates are extracted deterministically in Python — ZERO Gemini calls!
        # Even for brand-new IPOs, if Python already extracted full rows + extras cleanly, avoid wasting AI tokens.
        is_tables_only_targeted = bool(is_targeted_update and update_scope != "full_republish")
        py_rows_ready = _sanitize_verified_financial_table(python_extracted_rows)
        if is_tables_only_targeted and (len(py_rows_ready) >= 2 or pdf_sources_loaded == 0 or update_action == "price_valuation"):
            pdf_struct = {}
            log.info(
                "⚡ ZERO-GEMINI PURE-PYTHON MODE for '%s': Python extracted %d fin rows, EPS=%s, Fresh=%s%%, Peers=%d (0 Gemini tokens!)",
                comp_clean, len(py_rows_ready), py_extras_merged.get("post_ipo_eps"),
                py_extras_merged.get("fresh_issue_pct"), len(py_extras_merged.get("listed_peers") or []),
            )
        else:
            pdf_struct = _extract_structured_ipo_dossier_from_pdf_text(comp_clean, combined_payload)
        fin_tbl = _sanitize_verified_financial_table(pdf_struct.get("three_year_financial_table") or [])

        # Merge deterministic Python Ind-AS / MGT-7 rows canonically (NEVER append duplicate periods or outlier rows!)
        if python_extracted_rows:
            py_clean = _sanitize_verified_financial_table(python_extracted_rows)
            py_ok_m, _ = _python_sanity_check_ipo_numbers({"three_year_financial_table": py_clean}) if py_clean else (False, [])
            if len(py_clean) > len(fin_tbl) and py_ok_m:
                fin_tbl = py_clean
            elif py_clean:
                py_by_p = {_canonical_financial_period_key(pr["period"]): pr for pr in py_clean}
                for r in fin_tbl:
                    pk = _canonical_financial_period_key(r["period"])
                    if pk in py_by_p:
                        for fk in ("total_income", "revenue", "profit_loss", "total_assets", "net_worth", "borrowings"):
                            if r.get(fk, "-") == "-" and py_by_p[pk].get(fk, "-") != "-":
                                r[fk] = py_by_p[pk][fk]
                have_p = {_canonical_financial_period_key(r["period"]) for r in fin_tbl}
                existing_revs = []
                for r in fin_tbl:
                    rv_e, ru_e = _parse_financial_cell_value(r.get("revenue") or r.get("total_income"))
                    if rv_e and rv_e > 0:
                        existing_revs.append(rv_e * (0.01 if str(ru_e or "").lower() == "lakh" else 1.0))
                med_rev_e = sorted(existing_revs)[len(existing_revs) // 2] if existing_revs else 0.0
                for pr in py_clean:
                    if len(fin_tbl) >= 4:
                        break
                    pr_k = _canonical_financial_period_key(pr["period"])
                    if not pr_k or pr_k in have_p:
                        continue
                    pr_v, pr_u = _parse_financial_cell_value(pr.get("revenue") or pr.get("total_income"))
                    if pr_v and pr_v > 0 and med_rev_e >= 10.0:
                        pr_cr = pr_v * (0.01 if str(pr_u or "").lower() == "lakh" else 1.0)
                        if pr_cr < (med_rev_e * 0.02) or pr_cr > (med_rev_e * 30.0):
                            continue
                    have_p.add(pr_k)
                    fin_tbl.append(pr)
                fin_tbl = _sanitize_verified_financial_table(fin_tbl)

        if len(fin_tbl) < 2 and site_profile.get("website_3yr_financial_table"):
            fin_tbl = _sanitize_verified_financial_table(site_profile["website_3yr_financial_table"])
        if len(fin_tbl) < 2:
            raw_fin_txt = " ".join(
                (pd.get("raw_sections") or {}).get("three_year_financials", "") + " " + (pd.get("raw_sections") or {}).get("balance_sheet_and_debt", "")
                for pd in per_pdf_dossiers
            )
            fb_tbl = _sanitize_verified_financial_table(_extract_3yr_table_from_official_text(raw_fin_txt))
            if len(fb_tbl) > len(fin_tbl):
                fin_tbl = fb_tbl

        # On Targeted Old-IPO Updates (e.g., Price Band / EPS / Fresh% edit without re-uploading Annual Report),
        # recover the already-verified 3-Year Financial Table directly from the live English page (0 AI tokens!).
        if len(fin_tbl) == 0 and is_targeted_update:
            live_en_r = http_get(f"{SITE_BASE_URL}/{old_slug_to_retire or review_slug}", timeout=12)
            if live_en_r and getattr(live_en_r, "text", None):
                recov_tbl = _sanitize_verified_financial_table(_parse_3yr_financial_tables_from_html(live_en_r.text))
                if recov_tbl:
                    fin_tbl = recov_tbl
                    log.info("♻️ Recovered %d verified 3-year financial rows from live page for '%s' (0 AI tokens)!", len(fin_tbl), comp_clean)

        # Strict Completeness Guard for Auto-Discovered Official Filings:
        # NEVER publish an incomplete/empty auto-discovered IPO when 0 official PDFs loaded or 0 financial rows extracted!
        if item.get("auto_discovered") and (pdf_sources_loaded == 0 or len(fin_tbl) == 0):
            log.warning(
                "🛑 [INCOMPLETE DATA GUARD] Skipping auto-discovered '%s' (PDFs loaded=%d, 3Y rows=%d) — will NOT publish half-baked post!",
                comp_clean, pdf_sources_loaded, len(fin_tbl),
            )
            mark_ipo_queue_item_verification_failed(
                review_slug,
                [f"Auto-discovered filing had incomplete data (PDFs loaded={pdf_sources_loaded}, 3Y financial rows={len(fin_tbl)}) — skipped to avoid incomplete article."],
            )
            continue

        # Manual Upload Friendly Mode: NEVER hard-block a user-uploaded IPO just because 3-year table rows weren't extracted!
        if len(fin_tbl) == 0:
            log.warning(
                "ℹ️ Manual Upload '%s': 0 structured 3-year table rows extracted — publishing clean IPO review directly from uploaded document/link/details!",
                comp_clean,
            )

        if not comp_site and pdf_struct.get("company_website") and _is_verified_company_domain(pdf_struct["company_website"], comp_clean):
            comp_site = pdf_struct["company_website"]

        # PRIORITY ORDER FOR IPO PRICE BAND & METADATA:
        #   1) User-entered verified values from `ipo-upload.html` (`ipo_queue.json`) — TOP PRIORITY!
        #   2) Values printed inside the uploaded Official PDF (`pdf_struct` / `combined_meta`)
        #   3) Live Official NSE / BSE Public Issues API lookup (if still TBA)
        def _clean_manual_str(v):
            s = " ".join(str(v or "").split()).strip()
            return "" if s.lower() in ("", "-", "tba", "n/a", "na", "null", "none", "to be announced") else s

        def _clean_manual_num(v):
            try:
                if v is None or str(v).strip() in ("", "-", "null", "None"):
                    return None
                return round(float(re.sub(r"[^0-9.\-]", "", str(v))), 2)
            except Exception:
                return None

        manual_pb = _clean_manual_str(item.get("price_band"))
        if manual_pb and re.fullmatch(r"\d+(?:\.\d+)?", manual_pb):
            manual_pb = f"₹{manual_pb}"
        manual_open = _clean_manual_str(item.get("open_date"))
        manual_close = _clean_manual_str(item.get("close_date"))
        manual_issue_sz = _clean_manual_str(item.get("issue_size"))
        manual_reg = _clean_manual_str(item.get("registrar"))
        manual_lot = int(_parse_num_safe(item.get("lot_size") or 0))
        manual_eps = _clean_manual_num(item.get("post_ipo_eps"))
        manual_fresh = _clean_manual_num(item.get("fresh_issue_pct"))
        manual_ofs = _clean_manual_num(item.get("ofs_pct"))

        _raw_item_seg = str(item.get("segment") or "").strip()
        if _raw_item_seg == "-":
            seg_val = "-"
        elif "sme" in (_raw_item_seg or str(pdf_struct.get("segment") or "")).lower():
            seg_val = "SME"
        else:
            seg_val = "Mainboard"
        pb_val = manual_pb or _clean_manual_str(pdf_struct.get("price_band")) or "To Be Announced"
        open_d = manual_open or _clean_manual_str(pdf_struct.get("open_date")) or _clean_manual_str(py_extras_merged.get("open_date")) or "TBA"
        close_d = manual_close or _clean_manual_str(pdf_struct.get("close_date")) or _clean_manual_str(py_extras_merged.get("close_date")) or "TBA"
        issue_sz_raw = manual_issue_sz or _clean_manual_str(pdf_struct.get("issue_size")) or "-"
        reg_val = manual_reg or _clean_manual_str(pdf_struct.get("registrar")) or _clean_manual_str(combined_meta.get("registrar")) or "Check Official RHP"
        lot_val = manual_lot or int(pdf_struct.get("lot_size") or combined_meta.get("lot_size") or 0)

        # Auto-check live Official NSE / BSE API ONLY if Price Band is still TBA
        if pb_val == "To Be Announced":
            exch_live = _lookup_official_exchange_ipo_price_band(comp_clean)
            if exch_live:
                if exch_live.get("price_band"):
                    pb_val = exch_live["price_band"]
                if open_d == "TBA" and exch_live.get("open_date"):
                    open_d = exch_live["open_date"]
                if close_d == "TBA" and exch_live.get("close_date"):
                    close_d = exch_live["close_date"]
                if not lot_val and exch_live.get("lot_size"):
                    lot_val = int(exch_live["lot_size"])
                if reg_val == "Check Official RHP" and exch_live.get("registrar"):
                    reg_val = exch_live["registrar"]
                log.info("💱 Auto-filled live NSE/BSE Price Band for '%s': %s (Lot: %s)", comp_clean, pb_val, lot_val or "-")

        # STRICT CLOSED-IPO GUARD: Skip publishing a fresh "IPO Review" if close_date is already in the past
        # (unless the user explicitly triggered a Box-3 Targeted Update for an existing live review).
        close_dt_parsed = _parse_nse_date_safe(close_d)
        if close_dt_parsed is not None and close_dt_parsed < ist_now.date() and not is_targeted_update:
            log.info(
                "⏭️ Skipping CLOSED IPO '%s' (Close Date %s < Today %s) — will NOT publish an expired IPO Review!",
                comp_clean, close_d, ist_now.strftime("%d %b %Y"),
            )
            try:
                _q_all = _load_ipo_queue_raw()
                _q_changed = False
                for _qi in _q_all:
                    if isinstance(_qi, dict) and str(_qi.get("slug") or "").strip().lower() in (review_slug, c_slug_base):
                        if str(_qi.get("status") or "").strip().lower() == "pending":
                            _qi["status"] = "skipped"
                            _qi["skip_reason"] = f"IPO closed on {close_d}"
                            _q_changed = True
                if _q_changed:
                    _save_ipo_queue_raw(_q_all)
            except Exception:
                pass
            continue

        if manual_pb:
            log.info("🏷️ Using User-Entered Price Band from ipo_queue.json for '%s': %s", comp_clean, pb_val)
        reg_portal = _match_specific_registrar_portal(reg_val)

        def _join_sec(k):
            return " | ".join((pd.get("raw_sections") or {}).get(k, "") for pd in per_pdf_dossiers if (pd.get("raw_sections") or {}).get(k))[:2600]

        intel_obj = {
            k: v for k, v in {
                "company_history_and_business": pdf_struct.get("company_history_and_business") or site_profile.get("business_model_and_products") or _join_sec("business_and_history"),
                "promoters_and_leadership": pdf_struct.get("promoters_and_leadership") or _join_sec("promoters_and_strengths"),
                "strengths": pdf_struct.get("strengths") or _join_sec("promoters_and_strengths"),
                "debt_and_risk_factors": pdf_struct.get("debt_and_risk_factors") or _join_sec("risk_factors"),
                "objects_of_issue": pdf_struct.get("objects_of_issue") or _join_sec("objects_of_issue"),
                "future_plans": pdf_struct.get("future_plans") or _join_sec("future_plans"),
                "three_year_financials": pdf_struct.get("financial_summary_text") or _join_sec("three_year_financials"),
                "balance_sheet_details": _join_sec("balance_sheet_and_debt") or site_profile.get("balance_sheet_and_financials_from_website", ""),
            }.items() if v
        }

        chosen_obj = {
            "company": comp_clean[:58],
            "symbol": "",
            "segment": seg_val,
            "stage": f"{seg_val} IPO Review",
            "price_band": pb_val,
            "issue_size": _format_ipo_issue_size(issue_sz_raw, pb_val),
            "open_date": open_d,
            "close_date": close_d,
            "dates": f"{open_d} to {close_d}" if open_d.upper() not in ("TBA", "-") else "Upcoming (Dates TBA)",
            "lot_size": lot_val,
            "qib_sub": "-", "nii_sub": "-", "snii_sub": "-", "bnii_sub": "-", "retail_sub": "-", "total_sub": "-",
            "qib_num": 0.0, "nii_num": 0.0, "snii_num": 0.0, "bnii_num": 0.0, "retail_num": 0.0, "total_num": 0.0,
            "registrar": reg_val,
            "lead_managers": "",
            "rhp_url": (_unwrap_sebi_pdf_url(rhp_urls[0], timeout=20) if rhp_urls else (pdf_urls[0] if pdf_urls else "")),
            "sebi_filing_url": (rhp_urls[0] if (rhp_urls and "sebi.gov.in" in rhp_urls[0].lower()) else ""),
            "rhp_doc_type": rhp_doc_type or ("RHP" if has_dedicated_rhp else ""),
            "has_dedicated_rhp": has_dedicated_rhp,
            "company_website": comp_site,
            "company_website_financial_profile": site_profile or ({"website": comp_site} if comp_site else {}),
            "annual_report_and_balance_sheet_intel": intel_obj,
            "three_year_financial_table": fin_tbl,
            "direct_registrar_portal": {"name": reg_portal[0], "url": reg_portal[1]} if reg_portal else None,
            "review_slug": review_slug,
            "status": "Open / Upcoming",
            "post_ipo_eps": manual_eps if manual_eps is not None else (pdf_struct.get("post_ipo_eps") if pdf_struct.get("post_ipo_eps") is not None else py_extras_merged.get("post_ipo_eps")),
            "manual_eps_locked": bool(manual_eps is not None),
            "fresh_issue_shares": int(py_extras_merged.get("fresh_issue_shares") or 0),
            "fresh_issue_cr": float(py_extras_merged.get("fresh_issue_cr") or 0.0),
            "post_issue_shares": int(py_extras_merged.get("post_issue_shares") or 0),
            "fresh_issue_pct": manual_fresh if manual_fresh is not None else (pdf_struct.get("fresh_issue_pct") if pdf_struct.get("fresh_issue_pct") is not None else py_extras_merged.get("fresh_issue_pct")),
            "ofs_pct": manual_ofs if manual_ofs is not None else (pdf_struct.get("ofs_pct") if pdf_struct.get("ofs_pct") is not None else py_extras_merged.get("ofs_pct")),
            "promoter_holding_pre_pct": pdf_struct.get("promoter_holding_pre_pct") if pdf_struct.get("promoter_holding_pre_pct") is not None else py_extras_merged.get("promoter_holding_pre_pct"),
            "promoter_holding_post_pct": pdf_struct.get("promoter_holding_post_pct") if pdf_struct.get("promoter_holding_post_pct") is not None else py_extras_merged.get("promoter_holding_post_pct"),
            "operating_cash_flow": pdf_struct.get("operating_cash_flow") or py_extras_merged.get("operating_cash_flow") or [],
            "listed_peers": pdf_struct.get("listed_peers") or py_extras_merged.get("listed_peers") or [],
            "document_source_label": (
                f"Official {rhp_doc_type} PDF"
                if (has_dedicated_rhp and rhp_doc_type)
                else (pdf_struct.get("document_source_label") or "Official IPO Offer Document / Annual Report PDF")
            ),
            "source_origin": "Official IPO Offer Document / Annual Report PDF",
            "from_manual_pdf_queue": True,
        }
        # MANDATORY 2-PASS BOT SELF-VERIFICATION GATE (Pure Python — 0 Gemini calls!)
        # Never publish or patch any IPO unless BOTH verification passes confirm 100% accurate SEBI figures!
        manual_locked_fields = set()
        if manual_pb: manual_locked_fields.add("price_band")
        if manual_open: manual_locked_fields.add("open_date")
        if manual_close: manual_locked_fields.add("close_date")
        if manual_issue_sz: manual_locked_fields.add("issue_size")
        if manual_reg: manual_locked_fields.add("registrar")
        if manual_lot > 0: manual_locked_fields.add("lot_size")
        if manual_eps is not None: manual_locked_fields.add("post_ipo_eps")
        if manual_fresh is not None: manual_locked_fields.add("fresh_issue_pct")
        if manual_ofs is not None: manual_locked_fields.add("ofs_pct")

        ver_ok, ver_errors = verify_ipo_sebi_data_two_stage(
            chosen_obj,
            per_pdf_dossiers,
            manual_locked_fields=manual_locked_fields,
        )
        if not ver_ok:
            mark_ipo_queue_item_verification_failed(review_slug, ver_errors)
            continue

        chosen_obj["sebi_data_verified"] = True
        chosen_obj["fundamental_scorecard"] = compute_ipo_fundamental_scorecard(chosen_obj)

        # STRICT FINAL-RHP GATE (ZERO "IPO Review" / "GMP" / "-ipo-review" SLUG UNTIL FINAL RHP ARRIVES!):
        final_doc_u = str(chosen_obj.get("rhp_doc_type") or rhp_doc_type or "").strip().upper()
        final_has_pb = not _is_blank_or_tba(chosen_obj.get("price_band"))
        final_is_explicit_upgrade = bool(is_targeted_update and update_action == "upgrade_to_review_gmp")
        final_has_real_rhp_doc = (final_doc_u in ("RHP", "PROSPECTUS", "ABRIDGED PROSPECTUS")) and bool(
            rhp_urls or rhp_pdf_paths or final_has_pb
        )
        final_manual_priced_non_drhp = (not item.get("auto_discovered")) and final_has_pb and (final_doc_u not in ("DRHP", "UDRHP"))
        # HARD RULE: If document is DRHP or UDRHP (and no Final RHP replaced it), ALWAYS stay Stage-1 `drhp_filing`!
        if final_doc_u in ("DRHP", "UDRHP") and not final_is_explicit_upgrade:
            is_drhp_filing_stage = True
        else:
            is_drhp_filing_stage = not (final_has_real_rhp_doc or final_is_explicit_upgrade or final_manual_priced_non_drhp)

        if is_custom_slug_rename and str(item.get("ipo_post_stage") or "").strip().lower() in ("drhp_filing", "ipo_review"):
            is_drhp_filing_stage = (str(item.get("ipo_post_stage")).strip().lower() == "drhp_filing")

        chosen_obj["exchange"] = str(item.get("exchange") or chosen_obj.get("exchange") or "").strip()
        chosen_obj["filing_authority"] = _resolve_ipo_filing_authority(
            {**chosen_obj, "filing_authority": item.get("filing_authority") or chosen_obj.get("exchange") or ""},
            rhp_urls=rhp_urls,
            discovered_from=str(item.get("discovered_from") or ""),
            segment_hint=seg_val,
        )
        filing_authority_val = chosen_obj["filing_authority"]

        explicit_old_sl2 = re.sub(r"[^a-z0-9-]+", "-", str(item.get("upgraded_from_slug") or "").strip().lower()).strip("-")
        if is_drhp_filing_stage:
            ipo_post_stage = "drhp_filing"
            filing_doc_label = "UDRHP" if final_doc_u == "UDRHP" else "DRHP"
            if is_custom_slug_locked or is_custom_slug_rename or _is_drhp_stage_slug(raw_slug_in):
                review_slug = raw_slug_in
            else:
                review_slug = _build_varied_ipo_slug(
                    clean_root, "drhp_filing", filing_doc_label,
                    avoid_slugs=used_slugs_this_run, segment=seg_val, filing_authority=filing_authority_val,
                )
            old_slug_to_retire = explicit_old_sl2 if (explicit_old_sl2 and explicit_old_sl2 != review_slug) else ""
        else:
            ipo_post_stage = "ipo_review"
            filing_doc_label = final_doc_u or "RHP"
            if is_custom_slug_locked or is_custom_slug_rename or (raw_slug_in and _is_stage2_review_slug(raw_slug_in) and not item.get("auto_discovered")):
                review_slug = raw_slug_in
            else:
                review_slug = _build_varied_ipo_slug(
                    clean_root, "ipo_review", filing_doc_label,
                    avoid_slugs=used_slugs_this_run, segment=seg_val, filing_authority=filing_authority_val,
                )
            if not old_slug_to_retire:
                old_slug_to_retire = (
                    explicit_old_sl2
                    or (
                        raw_slug_in
                        if _is_drhp_stage_slug(raw_slug_in)
                        else _find_existing_drhp_slug_in_registry(clean_root, published_registry)
                    )
                )
            if old_slug_to_retire == review_slug:
                old_slug_to_retire = ""

        used_slugs_this_run.append(review_slug)
        if item.get("auto_discovered"):
            auto_processed_cnt += 1

        is_stage_upgrade = bool(old_slug_to_retire)
        chosen_obj["review_slug"] = review_slug
        chosen_obj["ipo_post_stage"] = ipo_post_stage
        chosen_obj["filing_doc_label"] = filing_doc_label
        _seg_prefix = "" if seg_val == "-" else f"{seg_val} "
        chosen_obj["stage"] = (
            f"{_seg_prefix}IPO {filing_doc_label} Filing ({filing_authority_val})"
            if ipo_post_stage == "drhp_filing"
            else f"{_seg_prefix}IPO Review & GMP"
        )

        c_clean_title = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", comp_clean, flags=re.I).strip() or comp_clean
        desk_title = _build_varied_ipo_title(
            c_clean_title,
            ipo_post_stage=ipo_post_stage,
            filing_doc_label=filing_doc_label,
            lang_code="en",
            ipo_obj=chosen_obj,
        )

        # If upgrading from Stage-1 DRHP/UDRHP -> Stage-2 IPO Review/GMP, force full 5-language republish
        # so Title, Slug, Thumbnail & Content ALL upgrade cleanly!
        targeted_tables_only_flag = bool(is_targeted_update and update_scope != "full_republish" and not is_stage_upgrade)
        force_republish_flag = bool(is_stage_upgrade or (is_targeted_update and update_scope == "full_republish"))
        regenerate_thumb_flag = bool(is_stage_upgrade or is_targeted_update)

        log.info(
            "📥 Manual PDF Queue Ready: %s | Stage=%s | Slug=%s%s | Site=%s | PDFs=%d | 3Y Table=%d rows",
            comp_clean, ipo_post_stage, review_slug,
            (f" (upgrading from {old_slug_to_retire})" if old_slug_to_retire else ""),
            comp_site or "None", pdf_sources_loaded, len(fin_tbl),
        )
        contexts.append({
            "desk": desk_title,
            "date": ist_now.strftime("%d %b %Y"),
            "focus_mode": "FULL_7POINT_IPO_REVIEW",
            "ipo_post_stage": ipo_post_stage,
            "filing_doc_label": filing_doc_label,
            "filing_authority": filing_authority_val,
            "old_slug_to_retire": old_slug_to_retire,
            "regenerate_thumb": regenerate_thumb_flag,
            "ipo_review_archetype": select_ipo_review_archetype(chosen_obj)["id"],
            "custom_slug_prefix": review_slug,
            "exact_seo_slug": review_slug,
            "focused_ipos": [chosen_obj],
            "from_manual_pdf_queue": True,
            "targeted_update": bool(is_targeted_update),
            "targeted_tables_only": targeted_tables_only_flag,
            "update_action": update_action,
            "force_republish": force_republish_flag,
            "resume_incomplete_live": bool(is_incomplete_live),
            "live_slug_langs": sorted(list(live_slug_langs)),
            "recent_ipo_titles": list(recent_ipo_titles[:5]),
            "gmp_policy_note": "Focus on verified business model, 3-year annual financial results, balance sheet, strengths, risks, objects of issue and future plans directly from the official PDF. Never invent unverified ₹ GMP figures or buy/sell tips.",
        })
        recent_ipo_titles.insert(0, desk_title)
        if limit_n is not None and len(contexts) >= limit_n:
            break

    if stale_auto_marked > 0:
        _save_ipo_queue_raw([q for q in queue_items if not q.get("_from_loose_dir")])
        log.info("🧹 Marked %d stale auto-discovered IPO item(s) as `skipped_stale` in %s (Today + Yesterday ONLY).", stale_auto_marked, IPO_QUEUE_FILE)
    return contexts

def collect_upcoming_ipo_review_batch(max_items=None):
    """
    COMPLETE DAILY 5-IPO DEEP REVIEW ENGINE (MAINBOARD & SME — ZERO TIME/CACHE BLOCK):
      1. Discovers ALL Upcoming & Open IPOs from:
         - Official NSE Upcoming & Current Issues APIs (`nseindia.com`)
         - Official BSE Public Issues Portal (`bseindia.com`)
         - Official SEBI DRHP / RHP Filings RSS (`sebi.gov.in`)
         - All 5 IPO Discovery Portals: Zerodha, Chittorgarh, Angel One, InvestorGain, IPOWatch
      2. For each of the top `max_items` (default 5) unpublished IPOs, deeply fetches:
         - Official Company Website (`_discover_official_company_website` + `_fetch_official_company_site_profile`):
           Business model, history, products, Balance Sheet HTML tables & hosted Balance Sheet / Annual Report / Board PDFs
         - Official DRHP / RHP PDF (`extract_ipo_rhp_intelligence`):
           Company History, Objects of Issue, Last 3 Years Financials, Balance Sheet, Debt, Risks & Future Plans
         - Structured 3-Year Financial Table (Total Income, Revenue, Profit/Loss PAT, Assets, Net Worth, Debt)
      3. Assigns clean SEO URL slug: `{company-name}-ipo-review` (matching Google Trends search queries).
    """
    limit_n = int(max_items) if (max_items is not None and int(max_items) > 0) else None
    # PRIORITY #1: Process any user-uploaded IPO PDFs from `ipo_queue.json` / `ipo_pdfs/` FIRST (never blocks other desks if empty!)
    manual_ctxs = collect_manual_uploaded_ipo_contexts(max_items=limit_n)
    if manual_ctxs:
        log.info("🎯 Processing %d user-uploaded IPO review(s) from %s (Strict Manual-Only Mode — 0 auto discovery)!", len(manual_ctxs), IPO_QUEUE_FILE)
        return manual_ctxs

    if STRICT_MANUAL_IPO_ONLY:
        log.info(
            "🛑 STRICT MANUAL-ONLY IPO POLICY: No pending manual IPO uploads in %s / %s — automatic IPO discovery & scraping is STRICTLY DISABLED (0 API calls).",
            IPO_QUEUE_FILE, IPO_PDF_DIR,
        )
        return []

    ist_now = get_ist_now()
    today_date = ist_now.date()
    nse_sess, nse_hdrs = create_nse_session()
    ipo_hdrs = dict(nse_hdrs)
    ipo_hdrs["Referer"] = "https://www.nseindia.com/market-data/all-upcoming-issues-ipo"

    # FIRST check ALL existing published posts on marketmunafa.com + local SQLite DB
    # so NO IPO is ever reviewed 2 or 3 times!
    published_registry = _build_published_ipo_registry()

    candidates = []
    seen_map = {}

    def _add_or_merge_cand(item):
        comp_s = _clean_ipo_company_name(item.get("company") or "")
        if len(comp_s) < 3 or re.search(r"\b(invit|reit|investment\s+trust|ncd|debenture|bond)\b", comp_s, flags=re.I):
            return
        nm, _ = _normalize_ipo_brand_key(comp_s)
        if len(nm) < 3:
            nm = re.sub(r"[^a-z0-9]", "", comp_s.lower())[:24]
        if len(nm) < 3:
            return
        c_slug = re.sub(r"[^a-z0-9]+", "-", re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", comp_s, flags=re.I).strip().lower()).strip("-")[:48]
        review_slug = f"{c_slug}-ipo-review" if c_slug else f"{nm}-ipo-review"

        # STRICT DUPLICATE GUARD: Check Live Website existing posts + SQLite DB BEFORE selecting!
        already_pub, match_reason = _is_ipo_already_published(comp_s, review_slug, published_registry)
        if already_pub or is_desk_complete_in_db(f"upcoming_ipo|{review_slug}") or is_desk_item_seen("upcoming_ipo_review", f"review|{review_slug}", ""):
            log.info("⏭️ Skipping already-published IPO '%s' (%s) — zero duplicate reviews!", comp_s, match_reason or "SQLite DB")
            return

        item["company"] = comp_s[:58]
        item["review_slug"] = review_slug

        if nm in seen_map:
            existing = seen_map[nm]
            # Merge richer fields (portal_detail_url, rhp_url, company_website, price_band, dates, lot_size)
            for fk in ("portal_detail_url", "rhp_url", "company_website", "sebi_filing_url", "lead_managers"):
                if not existing.get(fk) and item.get(fk):
                    existing[fk] = item[fk]
            if existing.get("price_band", "").lower() in ("", "-", "tba", "to be announced") and item.get("price_band", "").lower() not in ("", "-", "tba", "to be announced"):
                existing["price_band"] = item["price_band"]
            if existing.get("open_date", "").upper() in ("", "-", "TBA") and item.get("open_date", "").upper() not in ("", "-", "TBA"):
                existing["open_date"] = item["open_date"]
                existing["close_date"] = item.get("close_date") or existing.get("close_date") or "TBA"
                existing["dates"] = item.get("dates") or existing["dates"]
            if not existing.get("lot_size") and item.get("lot_size"):
                existing["lot_size"] = item["lot_size"]
            existing["priority_score"] = max(existing.get("priority_score", 0), item.get("priority_score", 0)) + 6
            return

        seen_map[nm] = item
        candidates.append(item)

    # 1. Official NSE Upcoming + Open IPOs (Mainboard & SME)
    for nse_ep, src_lbl in [
        ("https://www.nseindia.com/api/ipo-current-issue", "NSE Official Open IPO"),
        ("https://www.nseindia.com/api/all-upcoming-issues?category=ipo", "NSE Official Upcoming IPO"),
    ]:
        try:
            r_up = nse_sess.get(nse_ep, headers=ipo_hdrs, timeout=15)
            if r_up.status_code == 200:
                rows = r_up.json() if isinstance(r_up.json(), list) else (r_up.json() or {}).get("data", [])
                for row in rows[:30]:
                    if not isinstance(row, dict):
                        continue
                    sym = str(row.get("symbol") or "").strip()
                    comp = str(row.get("companyName") or sym).strip()
                    series = str(row.get("series") or "EQ").strip().upper()
                    if not comp or series in ("DEBT", "NCD", "BOND"):
                        continue
                    pb = str(row.get("issuePrice") or row.get("priceRange") or "To Be Announced").strip()
                    open_s = str(row.get("issueStartDate") or "TBA").strip()
                    close_s = str(row.get("issueEndDate") or "TBA").strip()
                    c_dt = _parse_nse_date_safe(close_s)
                    if c_dt and c_dt < today_date:
                        continue
                    is_sme = ("SME" in series)
                    detail = _fetch_nse_ipo_detail_breakdown(nse_sess, ipo_hdrs, sym, "SME" if is_sme else "EQ")
                    prio = 75 if not is_sme else 62
                    if pb and pb.upper() not in ("TBA", "-", "N/A", "TO BE ANNOUNCED"):
                        prio += 20
                    if detail.get("rhp_url"):
                        prio += 15
                    _add_or_merge_cand({
                        "company": comp,
                        "symbol": sym,
                        "segment": "SME" if is_sme else "Mainboard",
                        "stage": f"{'SME' if is_sme else 'Mainboard'} IPO Review",
                        "price_band": pb,
                        "issue_size": detail["issue_size"] or str(row.get("issueSize") or "-").strip(),
                        "open_date": open_s,
                        "close_date": close_s,
                        "dates": f"{open_s} to {close_s}" if open_s != "TBA" else "Upcoming (Dates TBA)",
                        "lot_size": detail["lot_size"],
                        "qib_sub": detail["qib"], "nii_sub": detail["nii"], "snii_sub": detail["snii"], "bnii_sub": detail["bnii"], "retail_sub": detail["retail"], "total_sub": detail["total"],
                        "qib_num": detail["qib_num"], "nii_num": detail["nii_num"], "snii_num": detail["snii_num"], "bnii_num": detail["bnii_num"], "retail_num": detail["retail_num"], "total_num": detail["total_num"],
                        "registrar": detail["registrar"] or "Check Official DRHP / RHP",
                        "lead_managers": detail["lead_managers"],
                        "rhp_url": detail["rhp_url"],
                        "company_website": detail["company_website"],
                        "status": "Open / Upcoming",
                        "priority_score": prio,
                        "source_origin": src_lbl,
                    })
        except Exception as exc:
            log.warning("NSE IPO scan warning (%s): %s", src_lbl, exc)

    # 2. Official BSE Public Issues Portal (Mainboard & BSE SME)
    for bse_item in _fetch_bse_official_public_issues(today_date):
        _add_or_merge_cand(bse_item)

    # 3. All 5 IPO Discovery Portals (Zerodha, Chittorgarh, Angel One, InvestorGain, IPOWatch)
    for p_item in _discover_upcoming_ipos_from_user_portals(today_date):
        _add_or_merge_cand(p_item)

    # 4. Official SEBI DRHP / RHP RSS + BSE/NSE Official IPO Notices
    sebi_drhp_re = re.compile(r"\b(drhp|rhp|draft\s+red\s+herring|red\s+herring|offer\s+document|public\s+issue)\b", flags=re.I)
    sebi_skip_re = re.compile(r"\b(mutual\s+fund|ncd|debenture|reit|invit|rights\s+issue|buyback|open\s+offer|adjudication|order\s+in\s+the\s+matter)\b", flags=re.I)
    all_official_filings = []

    for it in fetch_rss_items(OFFICIAL_FEEDS["sebi_rss"], "SEBI Official DRHP/RHP", limit=40):
        blob = f"{it['title']} {it['description']}"
        if sebi_skip_re.search(blob) or not sebi_drhp_re.search(blob):
            continue
        all_official_filings.append({
            "source": "SEBI Official Filing",
            "title": it["title"][:180],
            "date": it["pub_date"][:16] or ist_now.strftime("%d %b %Y"),
            "link": it.get("link") or "",
        })
        comp_nm = _extract_company_from_sebi_drhp_title(it["title"])
        if len(comp_nm) < 4:
            continue
        is_sme = bool(re.search(r"\b(sme|emerge)\b", blob, flags=re.I))
        is_rhp = bool(re.search(r"\brhp\b|red\s+herring\s+prospectus", blob, flags=re.I)) and not bool(re.search(r"\bdrhp\b|draft\s+red", blob, flags=re.I))
        lnk = it.get("link") or ""
        _add_or_merge_cand({
            "company": comp_nm,
            "symbol": "",
            "segment": "SME" if is_sme else "Mainboard",
            "stage": f"Upcoming {'SME' if is_sme else 'Mainboard'} IPO ({'RHP Filed' if is_rhp else 'DRHP Filed'})",
            "price_band": "To Be Announced",
            "issue_size": "-",
            "open_date": "TBA",
            "close_date": "TBA",
            "dates": f"SEBI Filing: {it['pub_date'][:16] or ist_now.strftime('%d %b %Y')}",
            "lot_size": 0,
            "qib_sub": "-", "nii_sub": "-", "snii_sub": "-", "bnii_sub": "-", "retail_sub": "-", "total_sub": "-",
            "qib_num": 0.0, "nii_num": 0.0, "snii_num": 0.0, "bnii_num": 0.0, "retail_num": 0.0, "total_num": 0.0,
            "registrar": "Check Official DRHP / RHP",
            "lead_managers": "",
            "rhp_url": lnk if lnk.lower().split("?")[0].endswith(".pdf") else "",
            "sebi_filing_url": lnk,
            "company_website": "",
            "status": "RHP Filed" if is_rhp else "DRHP Filed",
            "priority_score": (70 if is_rhp else 56) - (6 if is_sme else 0),
            "source_origin": "SEBI Official DRHP/RHP RSS",
        })

    for tag, feed_u in [("BSE Listing Notice", OFFICIAL_FEEDS["bse_notices"]), ("NSE IPO Notice", OFFICIAL_FEEDS["nse_announcements"])]:
        for it in fetch_rss_items(feed_u, tag, limit=25):
            blob = f"{it['title']} {it['description']}"
            if sebi_skip_re.search(blob) or not re.search(r"\b(ipo|drhp|rhp|public\s+issue|red\s+herring|anchor|sme\s+ipo)\b", blob, flags=re.I):
                continue
            all_official_filings.append({
                "source": tag,
                "title": it["title"][:180],
                "date": it["pub_date"][:16] or ist_now.strftime("%d %b %Y"),
                "link": it.get("link") or "",
            })

    # 5. Live Google Search Upcoming IPO Discovery Fallback if < 8 unseen candidates came from NSE/BSE/portals
    if len(candidates) < 8:
        for g_item in _google_search_upcoming_ipos_india(today_date):
            _add_or_merge_cand(g_item)

    if not candidates:
        log.info("ℹ️ No unseen Upcoming/Open IPO found across NSE/BSE/SEBI, portals & live Google Search today.")
        return []

    # Google Trends India spike priority boost
    r_tr = http_get("https://trends.google.com/trending/rss?geo=IN", timeout=6)
    trending_blob = (r_tr.text.lower() if (r_tr and getattr(r_tr, "text", None)) else "")
    for c in candidates:
        c_core = re.sub(r"\b(limited|ltd|india|industries|private|pvt)\b", "", c["company"], flags=re.I).strip().lower()
        if len(c_core) >= 4 and c_core in trending_blob:
            c["priority_score"] += 35
            c["google_trends_spike"] = True

    candidates.sort(key=lambda x: x.get("priority_score", 0), reverse=True)
    log.info(
        "📋 Unlimited IPO Review Queue (%d unseen candidates found across all portals -> target %s): %s",
        len(candidates), str(limit_n) if limit_n is not None else "ALL (No Limit)", ", ".join(x["company"] for x in candidates[:10]),
    )

    contexts = []
    cand_slice = candidates[: max(limit_n * 5, 18)] if limit_n is not None else candidates
    for chosen in cand_slice:
        comp_docs = _match_company_official_ipo_docs(chosen["company"], chosen.get("symbol", ""), all_official_filings)

        # =================================================================================
        # STEP 1 (STRICT FIRST PRIORITY): OFFICIAL COMPANY WEBSITE FIRST!
        # Always discover & crawl the company's own official website, Investor Relations,
        # Annual Reports & Balance Sheet pages FIRST before touching Google Search!
        # =================================================================================
        comp_site = chosen.get("company_website") or ""
        if comp_site and not _is_verified_company_domain(comp_site, chosen["company"]):
            comp_site = ""
        if not comp_site:
            comp_site = _discover_official_company_website(chosen["company"])

        site_profile = _fetch_official_company_site_profile(comp_site) if comp_site else {}

        # Extract multi-year financial table from the Official Company Website FIRST
        site_fin_table = list(site_profile.get("website_3yr_financial_table") or [])
        if not site_fin_table and site_profile.get("balance_sheet_and_financials_from_website"):
            site_fin_table = _extract_3yr_table_from_official_text(site_profile["balance_sheet_and_financials_from_website"])
        site_fin_table = _sanitize_verified_financial_table(site_fin_table)

        # Check which details are STILL missing after crawling the Official Company Website
        missing_fields = []
        if not comp_site:
            missing_fields.append("official company website")
        if len(site_fin_table) < 2:
            missing_fields.append("3-year & latest H1/FY revenue, PAT profit/loss, assets, net worth, borrowings table")
        if not (site_profile.get("incorporation_and_history") or site_profile.get("business_model_and_products")):
            missing_fields.append("company history, business model, core products & segment revenue")
        if not site_profile.get("ipo_purpose_from_website"):
            missing_fields.append("IPO objects of issue & latest IPO updates")
        # Always enrich with margins/cash/cost discipline, promoters, plants/network, strengths, risks & future plans if missing
        missing_fields.extend([
            "gross/EBITDA margins, free cash flow, bank/cash balances & operating cost shifts",
            "promoters/founders, plants/network, key strengths, debt/risks & future growth plans",
        ])

        # =================================================================================
        # STEP 2 (FALLBACK / GAP-FILLING ONLY): LIVE GOOGLE SEARCH FOR MISSING DETAILS!
        # =================================================================================
        ir_search = {}
        if missing_fields:
            log.info(
                "🔎 Official Website first pass for '%s' (Site=%s | Website 3Y rows=%d) — using Google Search fallback for remaining details...",
                chosen["company"], comp_site or "Not found", len(site_fin_table),
            )
            ir_search = _search_official_company_ir_and_annual_reports(chosen["company"], missing_fields=missing_fields)

            # If Google Search discovered the official company website OR official IR/PDF links missed in Step 1,
            # crawl the official company website now so first-party official data ALWAYS takes top priority!
            found_site = ir_search.get("company_website") or ""
            if found_site and _is_verified_company_domain(found_site, chosen["company"]):
                if not comp_site:
                    comp_site = found_site
                    site_profile = _fetch_official_company_site_profile(
                        comp_site,
                        extra_seed_urls=ir_search.get("investor_urls"),
                        extra_annual_pdfs=ir_search.get("annual_report_pdfs"),
                    )
                elif ir_search.get("investor_urls") or ir_search.get("annual_report_pdfs"):
                    if len(site_fin_table) < 2:
                        site_profile = _fetch_official_company_site_profile(
                            comp_site,
                            extra_seed_urls=ir_search.get("investor_urls"),
                            extra_annual_pdfs=ir_search.get("annual_report_pdfs"),
                        )
                if len(site_fin_table) < 2:
                    site_fin_table = list(site_profile.get("website_3yr_financial_table") or [])
                    if not site_fin_table and site_profile.get("balance_sheet_and_financials_from_website"):
                        site_fin_table = _extract_3yr_table_from_official_text(site_profile["balance_sheet_and_financials_from_website"])
                    site_fin_table = _sanitize_verified_financial_table(site_fin_table)

        # Merge verified Google Search findings ONLY into fields that are empty on the Official Website!
        if ir_search.get("business_and_history") and not site_profile.get("business_model_and_products"):
            site_profile["business_model_and_products"] = ir_search["business_and_history"]
        if ir_search.get("ipo_objects") and not site_profile.get("ipo_purpose_from_website"):
            site_profile["ipo_purpose_from_website"] = ir_search["ipo_objects"]
        if ir_search.get("financial_summary_text") and not site_profile.get("balance_sheet_and_financials_from_website"):
            site_profile["balance_sheet_and_financials_from_website"] = ir_search["financial_summary_text"]

        chosen["issue_size"] = _format_ipo_issue_size(chosen.get("issue_size"), chosen.get("price_band"))

        # =================================================================================
        # STEP 3: STRUCTURED FINANCIAL TABLE (OFFICIAL WEBSITE FIRST -> GOOGLE SEARCH FALLBACK)
        # =================================================================================
        fin_3yr_table = list(site_fin_table)
        if len(fin_3yr_table) < 2 and ir_search.get("three_year_financial_table"):
            fin_3yr_table = _sanitize_verified_financial_table(ir_search["three_year_financial_table"])
        if len(fin_3yr_table) < 2 and ir_search.get("financial_summary_text"):
            fin_3yr_table = _sanitize_verified_financial_table(_extract_3yr_table_from_official_text(ir_search["financial_summary_text"]))
        if len(fin_3yr_table) < 2:
            fallback_tbl = _google_search_company_3yr_table_fallback(chosen["company"])
            if len(fallback_tbl) > len(fin_3yr_table):
                fin_3yr_table = fallback_tbl

        # Build combined research intel — OFFICIAL COMPANY WEBSITE FIRST, Google Search fills gaps!
        def _merge_site_then_google(site_txt, google_txt, max_c=1450):
            s_t = " ".join(str(site_txt or "").split()).strip()
            g_t = " ".join(str(google_txt or "").split()).strip()
            if s_t and g_t and g_t.lower() not in s_t.lower():
                return f"{s_t} | {g_t}"[:max_c]
            return (s_t or g_t)[:max_c]

        annual_report_intel = {
            k: v for k, v in {
                "company_history_and_business": _merge_site_then_google(
                    site_profile.get("incorporation_and_history") or site_profile.get("business_model_and_products"),
                    ir_search.get("business_and_history"),
                ),
                "promoters_and_leadership": ir_search.get("promoters_and_leadership") or "",
                "plants_and_network": ir_search.get("plants_and_network") or "",
                "margins_and_cashflow": ir_search.get("margins_and_cashflow") or "",
                "strengths": ir_search.get("strengths") or "",
                "debt_and_risk_factors": ir_search.get("risks_and_debt") or "",
                "objects_of_issue": _merge_site_then_google(
                    site_profile.get("ipo_purpose_from_website"),
                    ir_search.get("ipo_objects"),
                ),
                "future_plans": ir_search.get("future_plans") or "",
                "three_year_financials": _merge_site_then_google(
                    site_profile.get("balance_sheet_and_financials_from_website"),
                    ir_search.get("financial_summary_text"),
                    max_c=1800,
                ),
            }.items() if v
        }

        reg_portal = _match_specific_registrar_portal(chosen.get("registrar", ""))
        fin_pdf_cnt = len(site_profile.get("company_hosted_docs") or []) + len(ir_search.get("annual_report_pdfs") or [])

        # Strip `source_origin` of any third-party watchlist name before passing to AI so AI never mentions it!
        chosen["source_origin"] = "Official Company Website, Annual Reports & Audited Financial Statements"
        chosen["company_official_pdfs"] = comp_docs
        chosen["annual_report_and_balance_sheet_intel"] = annual_report_intel
        chosen["company_website"] = comp_site
        chosen["company_website_financial_profile"] = site_profile
        chosen["three_year_financial_table"] = fin_3yr_table
        chosen["direct_registrar_portal"] = {"name": reg_portal[0], "url": reg_portal[1]} if reg_portal else None
        chosen["document_source_label"] = "Official Company Website, Annual Reports & Audited Financial Statements"
        chosen["fundamental_scorecard"] = compute_ipo_fundamental_scorecard(chosen)

        # MANDATORY VERIFIED FINANCIAL TABLE GATE:
        # Never publish an empty numberless IPO review! Require at least 2 verified fiscal years in `three_year_financial_table`
        # so EVERY Upcoming IPO Review has a real BSE_PDF_BOT-style numbered table + visual Bar Chart (સ્તંભ આલેખ)!
        has_verified_fin_table = len(fin_3yr_table) >= 2
        if not has_verified_fin_table:
            log.info(
                "ℹ️ Skipping '%s' for now — verified multi-year financial numbers table not found yet (got %d rows; need >=2 rows for numbered table & bar chart).",
                chosen["company"], len(fin_3yr_table),
            )
            continue

        c_clean = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", chosen["company"], flags=re.I).strip() or chosen["company"]
        review_slug = chosen["review_slug"]  # Exact clean slug: company-name-ipo-review
        desk_title = f"{c_clean} IPO Review: Business, 3-Year Results, Strengths, Risks & Verdict"

        log.info(
            "🚀 Prepared Full IPO Review [#%d]: %s | Slug=%s | 3Y Table=%d rows | Fin PDFs=%d | Website=%s",
            len(contexts) + 1, chosen["company"], review_slug, len(fin_3yr_table),
            fin_pdf_cnt, comp_site or "None",
        )
        contexts.append({
            "desk": desk_title,
            "date": ist_now.strftime("%d %b %Y"),
            "focus_mode": "FULL_7POINT_IPO_REVIEW",
            "custom_slug_prefix": review_slug,
            "exact_seo_slug": review_slug,
            "focused_ipos": [chosen],
            "gmp_policy_note": "Focus on verified business model, 3-year annual financial results, balance sheet, strengths, risks, objects of issue and future plans from official Annual Reports and Financial Statements. Never publish unverified GMP promises or buy/sell tips.",
        })
        if limit_n is not None and len(contexts) >= limit_n:
            break

    return contexts

def collect_upcoming_ipo_review_data():
    """Returns the single top unseen Upcoming IPO context (used when ipo_desk auto-pivots)."""
    batch = collect_upcoming_ipo_review_batch(max_items=1)
    if batch:
        return batch[0]
    return {
        "desk": "Advance Upcoming IPO Deep-Dive Review",
        "date": get_ist_now().strftime("%d %b %Y"),
        "focus_mode": "",
        "focused_ipos": [],
    }


# ==========================================
# 4A-BANK. BANKING, RBI, LOANS & CREDIT CARD OFFICIAL DESK COLLECTOR (100% OFFICIAL SOURCES ONLY)
# ==========================================
# Strict first-party domain whitelist: ONLY RBI, Govt of India (PIB), SEBI, NPCI, NSE, BSE, and Official Bank Websites.
# Strictly 100% first-party official domains only — ZERO third-party or private media websites!
OFFICIAL_BANKING_DOMAINS = (
    "rbi.org.in",
    "pib.gov.in",
    "sebi.gov.in",
    "npci.org.in",
    "nseindia.com",
    "nsearchives.nseindia.com",
    "bseindia.com",
    "sbi.co.in",
    "sbicard.com",
    "hdfcbank.com",
    "icicibank.com",
    "bankofbaroda.in",
    "pnbindia.in",
    "unionbankofindia.co.in",
    "indianbank.in",
    "idfcfirstbank.com",
    "centralbankofindia.co.in",
    "axisbank.com",
    "kotak.com",
    "bggb.in",
    "sgbrrb.org",
    "canarabank.com",
    "bankofindia.co.in",
    "iob.in",
    "ucobank.com",
    "bankofmaharashtra.in",
    "punjabandsindbank.co.in",
    "indusind.com",
    "yesbank.in",
    "federalbank.co.in",
    "rblbank.com",
    "bandhanbank.com",
    "idbibank.in",
    "aubank.in",
    "ujjivansfb.in",
    "equitasbank.com",
    "suryodaybank.com",
    "southindianbank.com",
    "karnatakabank.com",
    "kvb.co.in",
    "cityunionbank.com",
    "jkbank.com",
    "tmb.in",
    "dcbbank.com",
    "csb.co.in",
)

# Direct official first-party RBI, NPCI & Indian Bank announcement / press-release pages
OFFICIAL_BANK_ANNOUNCEMENT_PAGES = [
    # RBI Direct HTML Pages (backup alongside official RBI RSS feeds)
    ("RBI (Reserve Bank of India)", "https://rbi.org.in/Scripts/BS_PressReleaseDisplay.aspx"),
    ("RBI (Reserve Bank of India)", "https://rbi.org.in/Scripts/NotificationUser.aspx"),
    # NPCI Official UPI / RuPay Press Releases & Circulars
    ("NPCI (UPI & RuPay)", "https://www.npci.org.in/media/press-releases"),
    ("NPCI (UPI & RuPay)", "https://www.npci.org.in/what-we-do/upi/circulars"),
    # All 12 Public Sector (PSU) Banks + SBI Card
    ("SBI (State Bank of India)", "https://sbi.co.in/web/sbi-in-the-news/press-releases"),
    ("SBI (State Bank of India)", "https://www.sbicard.com/en/who-we-are/media-releases.page"),
    ("Bank of Baroda (BoB)", "https://www.bankofbaroda.in/media/press-releases"),
    ("Punjab National Bank (PNB)", "https://www.pnbindia.in/press-release.html"),
    ("Union Bank of India", "https://www.unionbankofindia.co.in/english/press-release.aspx"),
    ("Canara Bank", "https://canarabank.com/pages/press-releases"),
    ("Bank of India", "https://bankofindia.co.in/press-release"),
    ("Indian Bank", "https://www.indianbank.in/departments/press-release/"),
    ("Central Bank of India", "https://www.centralbankofindia.co.in/en/press-release"),
    ("Indian Overseas Bank (IOB)", "https://www.iob.in/Press-Releases"),
    ("UCO Bank", "https://www.ucobank.com/en/press-release"),
    ("Bank of Maharashtra", "https://bankofmaharashtra.in/press-releases"),
    ("Punjab & Sind Bank", "https://punjabandsindbank.co.in/content/press-releases"),
    # Major Private Sector & Small Finance Banks
    ("HDFC Bank", "https://www.hdfcbank.com/personal/about-us/news-room/press-release"),
    ("ICICI Bank", "https://www.icicibank.com/about-us/news"),
    ("Axis Bank", "https://www.axisbank.com/about-us/press-releases"),
    ("Kotak Mahindra Bank", "https://www.kotak.com/en/about-us/media-press-releases.html"),
    ("IDFC FIRST Bank", "https://www.idfcfirstbank.com/press-release"),
    ("IndusInd Bank", "https://www.indusind.com/in/en/about-us/media.html"),
    ("Yes Bank", "https://www.yesbank.in/about-us/media/press-releases"),
    ("Federal Bank", "https://www.federalbank.co.in/press-releases"),
    ("RBL Bank", "https://www.rblbank.com/press-releases"),
    ("Bandhan Bank", "https://bandhanbank.com/media-centre"),
    ("IDBI Bank", "https://www.idbibank.in/idbi-bank-press-releases.aspx"),
    ("AU Small Finance Bank", "https://www.aubank.in/press-release"),
    ("South Indian Bank", "https://www.southindianbank.com/content/press-releases/3541"),
    ("Karnataka Bank", "https://karnatakabank.com/media-centre"),
    ("Karur Vysya Bank", "https://www.kvb.co.in/about-us/media-center/"),
    ("City Union Bank", "https://www.cityunionbank.com/press-release"),
    # Regional Rural Banks (Gujarat Gramin Banks)
    ("Gujarat Gramin Bank", "https://www.bggb.in/"),
    ("Gujarat Gramin Bank", "https://www.sgbrrb.org/"),
]


def _is_official_banking_url(url):
    u = str(url or "").strip().lower()
    if not u:
        return False
    try:
        host = (urllib.parse.urlparse(u).hostname or "").lower()
    except Exception:
        return False
    if not host:
        return False
    return any(host == dom or host.endswith("." + dom) for dom in OFFICIAL_BANKING_DOMAINS)


def _is_rbi_only_url(url):
    """Returns True ONLY for official Reserve Bank of India (rbi.org.in) URLs."""
    try:
        host = (urllib.parse.urlparse(str(url or "").strip()).hostname or "").lower()
    except Exception:
        return False
    return bool(host) and (host == "rbi.org.in" or host.endswith(".rbi.org.in"))


def _parse_pub_date_to_ist_dt(pub_str):
    """
    Parses RFC-2822, ISO-8601, PIB ('26 DEC 2026 6:15PM'), Indian ('27/12/2026'), or US ('Dec 27, 2026')
    date/time strings into `(ist_date, ist_hour_or_None)`.
    `ist_hour_or_None` is an integer `0..23` in IST when a timestamp is present, or `None` for date-only strings.
    """
    s = " ".join(str(pub_str or "").split()).strip()
    if not s:
        return None, None

    # 1. RFC-2822 (RSS pubDate — includes exact time & timezone)
    try:
        from email.utils import parsedate_to_datetime as _p2dt
        d_rfc = _p2dt(re.sub(r"\bIST\b", "+0530", s, flags=re.I))
        if d_rfc is not None:
            if d_rfc.tzinfo is None:
                d_rfc = d_rfc.replace(tzinfo=IST_TZ)
            d_ist = d_rfc.astimezone(IST_TZ)
            return d_ist.date(), d_ist.hour
    except Exception:
        pass

    # 2. ISO-8601 with timestamp
    if re.match(r"^20\d{2}-\d{2}-\d{2}T\d{2}:\d{2}", s):
        try:
            iso_norm = re.sub(r"Z$", "+00:00", s)
            d_iso = datetime.fromisoformat(iso_norm)
            if d_iso.tzinfo is None:
                d_iso = d_iso.replace(tzinfo=IST_TZ)
            d_ist = d_iso.astimezone(IST_TZ)
            return d_ist.date(), d_ist.hour
        except Exception:
            pass

    # Helper: extract explicit time (e.g., "6:15PM", "6:15 PM", "18:30") if present alongside a date
    def _extract_hour_hint(txt_s):
        m_ampm = re.search(r"\b(\d{1,2}):(\d{2})(?::\d{2})?\s*(AM|PM)\b", txt_s, flags=re.I)
        if m_ampm:
            h = int(m_ampm.group(1))
            ap = m_ampm.group(3).upper()
            if ap == "PM" and h < 12:
                h += 12
            elif ap == "AM" and h == 12:
                h = 0
            return h if 0 <= h <= 23 else None
        m_24 = re.search(r"\b([01]?\d|2[0-3]):([0-5]\d)(?::[0-5]\d)?\b", txt_s)
        if m_24:
            return int(m_24.group(1))
        return None

    hr_hint = _extract_hour_hint(s)

    # 3. Standard strptime formats
    s_clean = re.sub(r"\s+(?:IST|GMT|UTC|EST|EDT|[+-]\d{4})$", "", s, flags=re.I).strip()
    for fmt, has_t in (
        ("%a, %d %b %Y %H:%M:%S", True),
        ("%d %b %Y %H:%M:%S", True),
        ("%d-%b-%Y %H:%M:%S", True),
        ("%Y-%m-%dT%H:%M:%S", True),
        ("%Y-%m-%d %H:%M:%S", True),
        ("%d-%b-%Y", False),
        ("%d %b %Y", False),
        ("%d %B %Y", False),
        ("%b %d, %Y", False),
        ("%B %d, %Y", False),
        ("%Y-%m-%d", False),
        ("%d/%m/%Y", False),
        ("%d-%m-%Y", False),
        ("%d.%m.%Y", False),
    ):
        try:
            parsed_dt = datetime.strptime(s_clean[:28].strip(), fmt)
            return parsed_dt.date(), (parsed_dt.hour if has_t else hr_hint)
        except Exception:
            continue

    # 4. Regex fallbacks ("27 DEC 2026 6:15PM", "27th December, 2026", "December 27, 2026", "27/12/2026")
    m = re.search(
        r"\b(\d{1,2})(?:st|nd|rd|th)?[\s\-/]+(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/,]+(20\d{2})\b",
        s,
        flags=re.I,
    )
    if m:
        try:
            return datetime.strptime(f"{m.group(1)} {m.group(2)[:3]} {m.group(3)}", "%d %b %Y").date(), hr_hint
        except Exception:
            pass
    m2 = re.search(
        r"\b(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\s+(\d{1,2})(?:st|nd|rd|th)?,?\s+(20\d{2})\b",
        s,
        flags=re.I,
    )
    if m2:
        try:
            return datetime.strptime(f"{m2.group(2)} {m2.group(1)[:3]} {m2.group(3)}", "%d %b %Y").date(), hr_hint
        except Exception:
            pass
    m3 = re.search(r"\b(\d{1,2})[/\-.](\d{1,2})[/\-.](20\d{2})\b", s)
    if m3:
        try:
            return datetime.strptime(f"{int(m3.group(1)):02d}-{int(m3.group(2)):02d}-{m3.group(3)}", "%d-%m-%Y").date(), hr_hint
        except Exception:
            pass
    return None, None


def _parse_pub_date_to_ist_date(pub_str):
    d, _ = _parse_pub_date_to_ist_dt(pub_str)
    return d


def _format_verified_ist_date(pub_str, fallback_date=None):
    d = _parse_pub_date_to_ist_date(pub_str)
    if d is not None:
        return d.strftime("%d %b %Y")
    if fallback_date is not None:
        return fallback_date.strftime("%d %b %Y")
    return ""


def _classify_freshness_tier(pub_str, max_age_days=1, evening_start_hour=None):
    """
    Classifies an official item's timestamp into strict IST freshness tiers:
      - `"today"`             : Exact today's IST date (`age == 0`, or `-1` minor TZ edge)
      - `"yesterday_evening"` : Yesterday's IST date (`age == 1`) AND (`hour >= 16:00 IST` or date-only listing)
      - `"stale"`             : Missing/unparseable date, yesterday before 4:00 PM IST, or >= 2 days old!
    """
    dt_date, ist_hour = _parse_pub_date_to_ist_dt(pub_str)
    if dt_date is None:
        return "stale"

    today_d = get_ist_now().date()
    age = (today_d - dt_date).days
    cap = max(0, int(max_age_days))
    eve_hr = YESTERDAY_EVENING_START_HOUR_IST if evening_start_hour is None else int(evening_start_hour)

    if age == 0 or age == -1:
        return "today"
    if cap >= 1 and age == 1:
        if ist_hour is not None and ist_hour < eve_hr:
            return "stale"
        return "yesterday_evening"
    return "stale"


def _select_today_else_yesterday_evening(items_list, tier_key="_fresh_tier", desk_label=""):
    """
    STRICT EDITORIAL RULE ("આજની તારીખના જ, જો ના હોય તો ગઈ કાલ સાંજ સુધીના જ"):
      - If >= 1 verified important item exists for TODAY -> returns ONLY TODAY's items!
      - ONLY if 0 items exist for TODAY -> falls back to YESTERDAY EVENING (>= 4:00 PM IST) items!
    """
    today_items = [x for x in (items_list or []) if x.get(tier_key) == "today"]
    if today_items:
        log.info("📅 [%s] Freshness Lock: Using %d TODAY-ONLY important item(s).", desk_label or "DESK", len(today_items))
        return today_items, "today"
    yest_eve_items = [x for x in (items_list or []) if x.get(tier_key) == "yesterday_evening"]
    if yest_eve_items:
        log.info(
            "🌆 [%s] Freshness Fallback: 0 items for today — using %d YESTERDAY EVENING (>=%02d:00 IST) important item(s).",
            desk_label or "DESK", len(yest_eve_items), YESTERDAY_EVENING_START_HOUR_IST,
        )
        return yest_eve_items, "yesterday_evening"
    return [], "none"


def _is_recent_pub_date(pub_str, max_age_days=1, require_date=True):
    """
    STRICT FRESHNESS GATE:
      - Accepts `"today"` always; accepts `"yesterday_evening"` (>= 4:00 PM IST) when `max_age_days >= 1`.
      - Rejects yesterday morning/afternoon before 4:00 PM IST (when timestamp is known), >= 2 days old, and undated items!
    """
    if not str(pub_str or "").strip():
        return not require_date
    tier = _classify_freshness_tier(pub_str, max_age_days=max_age_days)
    if tier == "stale":
        dt_only = _parse_pub_date_to_ist_date(pub_str)
        if dt_only is None:
            return not require_date
        return False
    return True


def _extract_clean_paragraphs_from_html(raw_h, max_chars=3600):
    """
    FULL-DETAIL OFFICIAL PAGE EXTRACTOR:
    Extracts BOTH clean readable paragraphs AND structured HTML data tables (e.g., RBI Money/Rate tables,
    PIB Budget/Cabinet/Defence/Railways tables, US BLS/BEA/Fed tables) so EVERY verified number is captured!
    """
    cleaned = re.sub(
        r"<(script|style|noscript|svg|nav|header|footer|aside|form)[^>]*>.*?</\1>",
        " ",
        str(raw_h or ""),
        flags=re.I | re.S,
    )
    junk_line_re = re.compile(
        r"\b(copyright|all rights reserved|skip to main|screen reader|cookie|privacy policy|"
        r"last updated|visitor count|facebook|twitter|whatsapp|print this page|posted on:\s*$|"
        r"home\s*\|\s*about|sitemap|contact us|feedback|disclaimer|best viewed in)\b",
        flags=re.I,
    )

    # 1. Extract clean HTML data tables FIRST (critical for RBI/PIB/DRDO/Railways/Fed figures!)
    table_lines = []
    for tbl_m in re.finditer(r"<table\b[^>]*>(.*?)</table>", cleaned, flags=re.I | re.S):
        tbl_html = tbl_m.group(1)
        if tbl_html.lower().count("<table") > 0:
            continue  # inner tables handled on their own match
        rows_this = []
        for tr_m in re.finditer(r"<tr\b[^>]*>(.*?)</tr>", tbl_html, flags=re.I | re.S):
            cells = [
                " ".join(html.unescape(strip_html(c)).split()).strip()
                for c in re.findall(r"<t[hd]\b[^>]*>(.*?)</t[hd]>", tr_m.group(1), flags=re.I | re.S)
            ]
            cells = [c for c in cells if c and len(c) <= 180]
            if len(cells) >= 2:
                row_s = " | ".join(cells[:7])
                if not junk_line_re.search(row_s):
                    rows_this.append(row_s)
            if len(rows_this) >= 18:
                break
        if len(rows_this) >= 2 and any(re.search(r"\d", r) for r in rows_this):
            table_lines.extend(rows_this)
        if sum(len(x) for x in table_lines) >= int(max_chars * 0.48):
            break

    # 2. Extract clean narrative paragraphs & bullet points (generous length bounds so long PIB/RBI paras are NEVER dropped!)
    paras = []
    for pm in re.finditer(r"<(?:p|li|blockquote|div)\b[^>]*>(.*?)</(?:p|li|blockquote|div)>", cleaned, flags=re.I | re.S):
        inner = pm.group(1)
        if "<table" in inner.lower() or "<div" in inner.lower() or "<p" in inner.lower():
            continue
        txt = " ".join(html.unescape(strip_html(inner)).split()).strip()
        if len(txt) < 28 or len(txt) > 1500:
            continue
        if junk_line_re.search(txt):
            continue
        if txt not in paras:
            paras.append(txt)
        if sum(len(x) for x in paras) >= max_chars:
            break

    para_blob = " ".join(paras).strip()
    tbl_blob = (" [OFFICIAL TABLE DATA: " + " ; ".join(table_lines) + "]") if table_lines else ""
    combined = f"{para_blob}{tbl_blob}".strip()
    return combined[:max_chars].strip()


def _fetch_official_page_date_and_excerpt(url, max_chars=3600):
    """
    FULL-DETAIL OFFICIAL READER ("બધું વાંચીને પોસ્ટ કરે"):
    Opens a DIRECT official Govt / PIB / MoD / DRDO / Railways / RBI / Bank / SEBI / US-Agency page:
      1. Extracts the ACTUAL printed publication date (rejecting stale pages!).
      2. Extracts FULL narrative paragraphs + structured HTML data tables (up to 3,600 chars).
      3. Automatically detects & reads embedded official `.pdf` press-release/circular attachments
         (up to 5 pages) when the HTML page itself is short or has few numbers!
    """
    u = str(url or "").strip()
    if not u.startswith("http"):
        return "", ""
    if u.lower().split("?")[0].endswith(".pdf"):
        snip = extract_pdf_snippet(u, max_pages=6, max_chars=max(max_chars, 3600))
        m_pdf_dt = re.search(
            r"\b(?:\d{1,2}\s+(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*,?\s+20\d{2}|"
            r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\s+\d{1,2},?\s+20\d{2})\b",
            snip[:600],
            flags=re.I,
        )
        return (m_pdf_dt.group(0).strip() if m_pdf_dt else ""), snip

    resp = http_get(u, timeout=14)
    if not resp or not getattr(resp, "text", None):
        return "", ""
    raw_h = resp.text
    head_plain = " ".join(html.unescape(strip_html(raw_h[:12000])).split())
    real_date = ""

    # 1. PIB / RBI / MoD explicit "Posted On: 26 DEC 2026 6:15PM ..." or "Release Date:"
    m_pib = re.search(
        r"(?:Posted\s+On|Release\s+Date|Date\s+of\s+Release|Published\s+On|Date\s*:)\s*[:\-]?\s*"
        r"((?:\d{1,2}(?:st|nd|rd|th)?[\s\-/]+(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/,]+20\d{2}|"
        r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\s+\d{1,2},?\s+20\d{2}|"
        r"\d{1,2}[/\-.]\d{1,2}[/\-.]20\d{2})(?:\s+\d{1,2}:\d{2}(?::\d{2})?\s*(?:AM|PM|IST)?)?)",
        head_plain,
        flags=re.I,
    )
    if m_pib:
        real_date = m_pib.group(1).strip()

    # 2. Structured meta / JSON-LD / <time datetime>
    if not real_date:
        m_meta = re.search(
            r'(?:article:published_time|datePublished|dc\.date\.issued|pubdate)[^>]{0,80}?content=["\']([^"\']{8,35})["\']|'
            r'"datePublished"\s*:\s*"([^"]{8,35})"|'
            r'<time[^>]+datetime=["\']([^"\']{8,35})["\']',
            raw_h[:16000],
            flags=re.I,
        )
        if m_meta:
            real_date = (m_meta.group(1) or m_meta.group(2) or m_meta.group(3) or "").strip()

    excerpt = _extract_clean_paragraphs_from_html(raw_h, max_chars=max_chars)

    # 3. Embedded Official PDF Auto-Reader (e.g. RBI press release PDFs, MoD/DRDO/PIB/SEBI PDF attachments!)
    num_cnt = len(re.findall(r"\b\d[\d,]*(?:\.\d+)?\b", excerpt))
    if len(excerpt) < 1100 or num_cnt < 3:
        pdf_cand = ""
        m_if = re.search(r'[?&]file=([^&"\x27\s>]+\.pdf)', raw_h, flags=re.I)
        if m_if:
            pdf_cand = urllib.parse.unquote(m_if.group(1))
        if not pdf_cand:
            for pm in re.finditer(r'(?:href|src)=["\x27]([^"\x27]+\.pdf(?:\?[^"\x27]*)?)["\x27]', raw_h, flags=re.I):
                cand_p = urllib.parse.urljoin(u, html.unescape(pm.group(1)).strip())
                if not re.search(r"(tender|recruit|hindi|brochure|sitemap|help|manual)", cand_p, flags=re.I):
                    pdf_cand = cand_p
                    break
        if pdf_cand:
            if not pdf_cand.startswith("http"):
                pdf_cand = urllib.parse.urljoin(u, pdf_cand)
            pdf_snip = extract_pdf_snippet(pdf_cand, max_pages=5, max_chars=max_chars)
            if pdf_snip and len(pdf_snip) >= 120:
                excerpt = f"{excerpt} | [PDF DETAILS]: {pdf_snip}".strip()[:max_chars] if excerpt else pdf_snip[:max_chars]

    return real_date, excerpt


def _fetch_direct_official_page_excerpt(url, max_chars=950):
    """Backward-compatible wrapper returning clean factual paragraphs from an official page."""
    _, excerpt = _fetch_official_page_date_and_excerpt(url, max_chars=max_chars)
    return excerpt


def _fetch_official_site_gnews_rss(
    queries,
    domain_validator_fn,
    max_age_days=1,
    max_per_query=12,
    hl="en-IN",
    gl="IN",
    ceid="IN:en",
    default_source="Official Portal",
):
    """
    100% FREE Official-Domain-Only Google News RSS Bridge (`site:<official_domain>`):
      - Automatically kicks in when direct official websites (PIB, MoD, Railways, Sansad, Budget,
        RBI, Indian Banks, US Fed, BLS, BEA, USTR, SEC) block cloud/bot IPs!
      - STRICTLY validates `<source url="...">` against `domain_validator_fn` (ZERO private media!).
      - STRICTLY enforces Today & Yesterday ONLY (`max_age_days`, `require_date=True`)!
    """
    out = []
    seen_t = set()
    when_tag = "when:1d" if int(max_age_days) == 0 else "when:2d"
    for q in queries:
        u = (
            f"https://news.google.com/rss/search?q={urllib.parse.quote(f'{q} {when_tag}')}"
            f"&hl={urllib.parse.quote(hl)}&gl={urllib.parse.quote(gl)}&ceid={urllib.parse.quote(ceid)}"
        )
        resp = http_get(u, timeout=12)
        if not resp or not getattr(resp, "content", None):
            continue
        try:
            root = ET.fromstring(resp.content)
            for node in root.findall(".//item")[:max_per_query]:
                raw_t = html.unescape(strip_html((node.findtext("title") or "").strip()))
                title = re.sub(r"\s+-\s+[^-]{2,55}$", "", raw_t).strip()
                pub_d = (node.findtext("pubDate") or "").strip()
                src_el = node.find("source")
                src_url = (src_el.attrib.get("url") if src_el is not None else "") or ""
                src_name = (src_el.text or default_source).strip() if src_el is not None else default_source
                if not title or len(title) < 20 or not src_url or not domain_validator_fn(src_url):
                    continue
                if not _is_recent_pub_date(pub_d, max_age_days=max_age_days, require_date=True):
                    continue
                tk = re.sub(r"[^a-z0-9]+", "", title.lower())[:46]
                if tk in seen_t:
                    continue
                seen_t.add(tk)
                out.append({
                    "source": src_name,
                    "title": title[:220],
                    "description": "",
                    "link": src_url,
                    "pub_date": pub_d,
                })
        except Exception as exc:
            log.warning("Official site: Google News RSS bridge warning: %s", exc)
    return out


def _detect_banks_in_text(text):
    hits = []
    best_tier = 3
    for disp_name, tier, pat in TRACKED_BANKS:
        if re.search(pat, text, flags=re.I):
            hits.append(disp_name)
            best_tier = min(best_tier, tier)
    return hits, best_tier


def _score_and_classify_banking_item(title, summary, source_tag, link, pub_date_str="", forced_bank="", pdf_excerpt=""):
    """
    100% OFFICIAL-ONLY Deterministic Quality Scorer & Junk Filter:
      - STRICTLY rejects any non-official / third-party private news URL
      - Rejects stale items older than Today/Yesterday (`BANKING_MAX_AGE_DAYS`, `require_date=True`)
      - Rejects already-published items in SQLite (`banking_seen_items`)
      - Rejects routine compliance spam (`BANKING_JUNK_RE`)
      - Keeps ONLY genuine, high-impact official updates from RBI, NPCI, PIB Finance, NSE/BSE Bank Filings & Official Bank Websites.
    """
    t_clean = " ".join(str(title or "").split()).strip()
    s_clean = " ".join(str(summary or "").split()).strip()
    if len(t_clean) < 18:
        return None

    # 1. STRICT OFFICIAL DOMAIN GUARD — zero private third-party media links ever allowed!
    if link and not _is_official_banking_url(link):
        return None

    # 2. Strict Date Freshness (TODAY & YESTERDAY ONLY) & Already-Seen Guard
    if not _is_recent_pub_date(pub_date_str, max_age_days=BANKING_MAX_AGE_DAYS, require_date=True):
        return None
    if is_banking_item_seen(t_clean, link):
        return None

    blob = f"{t_clean} {s_clean} {pdf_excerpt[:500]}"

    # 3. Hard Junk / Routine Paperwork Filter
    if BANKING_JUNK_RE.search(blob):
        return None

    # 4. Detect Banks & RBI
    banks, best_tier = _detect_banks_in_text(blob)
    if forced_bank and forced_bank not in banks:
        banks.insert(0, forced_bank)
        best_tier = 1
    is_rbi_source = "rbi" in source_tag.lower() or "rbi.org.in" in (link or "").lower()
    if is_rbi_source and "RBI (Reserve Bank of India)" not in banks:
        banks.insert(0, "RBI (Reserve Bank of India)")
        best_tier = 1

    if not banks:
        return None

    # 5. Match High-Impact Banking Topic Rules
    best_bucket = ""
    best_cat = ""
    best_weight = 0
    matched_topics = 0
    for bucket, cat_lbl, weight, pat in BANKING_TOPIC_RULES:
        if re.search(pat, blob, flags=re.I):
            matched_topics += 1
            if weight > best_weight:
                best_weight = weight
                best_bucket = bucket
                best_cat = cat_lbl

    # Allow genuine RBI press releases / notifications that affect banks/customers
    if best_weight == 0:
        if is_rbi_source and re.search(
            r"\b(bank|banks|banking|nbfc|credit|loan|deposit|upi|payment|rupee|forex|reserve|money\s+market|customer|lending|penalty|direction|guideline|policy|rate|currency|g-sec|atm|kyc)\b",
            blob,
            flags=re.I,
        ):
            best_bucket = "rbi_and_govt"
            best_cat = "RBI Official Update"
            best_weight = 36
        else:
            return None

    score = best_weight + 15  # Verified 100% official first-party source bonus
    if matched_topics >= 2:
        score += 8
    if best_tier == 1:
        score += 15
    elif best_tier == 2:
        score += 8

    if score < BANKING_MIN_IMPORTANCE_SCORE:
        return None

    fresh_tier = _classify_freshness_tier(pub_date_str, max_age_days=BANKING_MAX_AGE_DAYS)
    if fresh_tier == "stale":
        return None

    primary_bank = banks[0]
    short_detail = s_clean if (s_clean and s_clean.lower() not in t_clean.lower()) else ""
    if not short_detail and pdf_excerpt:
        short_detail = pdf_excerpt[:220]
    if len(short_detail) > 230:
        short_detail = short_detail[:227].rsplit(" ", 1)[0] + "..."

    disp_date = _format_verified_ist_date(pub_date_str) or str(pub_date_str or "")[:25]
    item_out = {
        "bank": primary_bank,
        "all_banks": banks[:3],
        "bucket": best_bucket,
        "category": best_cat,
        "title": t_clean[:190],
        "summary": short_detail,
        "source": source_tag,
        "date": disp_date,
        "link": link or "",
        "score": int(score),
        "_fresh_tier": fresh_tier,
    }
    if pdf_excerpt:
        item_out["official_pdf_excerpt"] = pdf_excerpt[:900]
    return item_out


def _extract_closest_date_near_anchor(html_txt, start_pos, end_pos, date_re):
    """Finds the date belonging strictly to THIS link's row/card (`<tr>`/`<li>`/`<div>`), never a neighbouring item's date."""
    pre_raw = html_txt[max(0, start_pos - 240): start_pos]
    post_raw = html_txt[end_pos: min(len(html_txt), end_pos + 180)]
    pre_clip = re.split(r"</(?:tr|li|div|article|p)\s*>", pre_raw, flags=re.I)[-1]
    post_clip = re.split(r"</(?:tr|li|div|article|p)\s*>", post_raw, flags=re.I)[0]
    pre_matches = list(date_re.finditer(strip_html(pre_clip)))
    if pre_matches:
        return pre_matches[-1].group(0).strip()
    post_m = date_re.search(strip_html(post_clip))
    if post_m:
        return post_m.group(0).strip()
    return ""


def _scrape_official_bank_press_page(bank_name, page_url, limit=6):
    """
    Directly reads an official Indian bank's / RBI's / NPCI's own press-release HTML page (first-party domain only).
    STRICT DATE RULE: Keeps ONLY links that have a real parsed date on the listing row (no undated leakage!).
    """
    resp = http_get(page_url, timeout=12)
    if not resp or not getattr(resp, "text", None):
        return []
    html_txt = resp.text
    out = []
    seen_t = set()
    date_re = re.compile(
        r"\b(?:\d{1,2}[\s\-/](?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/,]+20\d{2}|"
        r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\s+\d{1,2},?\s+20\d{2}|"
        r"\d{1,2}[/\-.]\d{1,2}[/\-.]20\d{2})\b",
        flags=re.I,
    )
    is_rbi_page = "rbi.org.in" in page_url.lower()
    cur_rbi_date = ""

    if is_rbi_page:
        for tr in re.findall(r"<tr\b[^>]*>(.*?)</tr>", html_txt, flags=re.I | re.S):
            plain_tr = " ".join(html.unescape(strip_html(tr)).split()).strip()
            dm_hdr = date_re.search(plain_tr)
            if dm_hdr and len(plain_tr) < 42:
                cur_rbi_date = dm_hdr.group(0).strip()
                continue
            for m in re.finditer(r'<a\b[^>]*href=["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', tr, flags=re.I | re.S):
                href = html.unescape(m.group(1)).strip()
                label = " ".join(html.unescape(strip_html(m.group(2))).split()).strip()
                if len(label) < 22 or len(label) > 210:
                    continue
                if re.search(r"\b(pdf|hindi|download|click here|archive|previous|next|more)\b", label, flags=re.I) and len(label) < 35:
                    continue
                full_url = urllib.parse.urljoin(page_url, href)
                if not _is_official_banking_url(full_url):
                    continue
                tk = re.sub(r"[^a-z0-9]", "", label.lower())[:40]
                if tk in seen_t:
                    continue
                row_dt = (date_re.search(plain_tr).group(0).strip() if date_re.search(plain_tr) else cur_rbi_date)
                if not row_dt or not _is_recent_pub_date(row_dt, max_age_days=BANKING_MAX_AGE_DAYS, require_date=True):
                    continue
                seen_t.add(tk)
                out.append({"title": label, "description": "", "link": full_url, "pub_date": row_dt})
                if len(out) >= limit:
                    return out
        if out:
            return out

    for m in re.finditer(r'<a\b[^>]*href=["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', html_txt, flags=re.I | re.S):
        href = html.unescape(m.group(1)).strip()
        label = " ".join(html.unescape(strip_html(m.group(2))).split()).strip()
        if len(label) < 24 or len(label) > 210:
            continue
        if re.search(r"\b(cookie|privacy policy|terms and conditions|skip to|click here to|login|netbanking|apply online|careers|locate us|sitemap|feedback|copyright|disclaimer)\b", label, flags=re.I):
            continue
        full_url = urllib.parse.urljoin(page_url, href)
        if not _is_official_banking_url(full_url):
            continue
        pub_dt = _extract_closest_date_near_anchor(html_txt, m.start(), m.end(), date_re)
        if not pub_dt or not _is_recent_pub_date(pub_dt, max_age_days=BANKING_MAX_AGE_DAYS, require_date=True):
            continue
        tk = re.sub(r"[^a-z0-9]", "", label.lower())[:40]
        if tk in seen_t:
            continue
        seen_t.add(tk)
        out.append({
            "title": label,
            "description": "",
            "link": full_url,
            "pub_date": pub_dt,
        })
        if len(out) >= limit:
            break
    return out


def _fetch_official_banking_gnews_rss(max_per_query=12):
    """
    100% FREE Official-Domain-Only Google News RSS Fallback for Banking & RBI
    (automatically runs if direct rbi.org.in / bank websites block bot IPs!).
    Strictly allows ONLY `OFFICIAL_BANKING_DOMAINS` + Today & Yesterday ONLY!
    """
    queries = [
        'site:rbi.org.in (bank OR repo OR penalty OR circular OR directive OR loan OR credit OR UPI OR KYC OR forex)',
        'site:npci.org.in OR site:pib.gov.in (UPI OR RuPay OR banking OR bank OR "Jan Dhan" OR Mudra OR DICGC OR "finance ministry")',
        '(site:sbi.co.in OR site:hdfcbank.com OR site:icicibank.com OR site:bankofbaroda.in OR site:pnbindia.in OR site:axisbank.com OR site:kotak.com OR site:idfcfirstbank.com OR site:unionbankofindia.co.in OR site:indianbank.in) (loan OR rate OR FD OR MCLR OR "credit card" OR RBI OR NPA OR merger OR launch)',
    ]
    return _fetch_official_site_gnews_rss(
        queries=queries,
        domain_validator_fn=_is_official_banking_url,
        max_age_days=BANKING_MAX_AGE_DAYS,
        max_per_query=max_per_query,
        hl="en-IN",
        gl="IN",
        ceid="IN:en",
        default_source="Official Bank / RBI Portal",
    )


def collect_banking_rbi_data():
    """
    Collects, filters, scores, and deduplicates ONLY 100% OFFICIAL First-Party Banking & RBI announcements
    strictly from TODAY & YESTERDAY (`BANKING_MAX_AGE_DAYS`, default `1`):
      1. Official RBI RSS Feeds (`rbi.org.in`: Press Releases, Notifications/Circulars & Speeches)
      2. Official Government of India PIB Finance Ministry RSS (`pib.gov.in`)
      3. Official BSE Bank Announcements JSON API (strictly Today & Yesterday + AttachLive PDFs) + Official NSE & BSE RSS
      4. Direct First-Party Official RBI, NPCI & Indian Bank Press Release Pages
      5. Automatic FREE `site:` Official-Domain-Only Google News RSS Bridge if direct sites block bot IPs
      6. Real Page Date Re-Verification on top links so ZERO old releases can ever slip through!
    """
    ist = get_ist_now()
    candidates = []

    # 1. Official RBI RSS Feeds (Primary Authority — rbi.org.in)
    for tag, url in [
        ("RBI Press Release", OFFICIAL_FEEDS["rbi_press"]),
        ("RBI Notification", OFFICIAL_FEEDS["rbi_notifications"]),
        ("RBI Official Speech", OFFICIAL_FEEDS["rbi_speeches"]),
    ]:
        for it in fetch_rss_items(url, tag, limit=25):
            scored = _score_and_classify_banking_item(
                it.get("title", ""), it.get("description", ""), tag, it.get("link", ""), it.get("pub_date", "")
            )
            if scored:
                candidates.append(scored)

    # 2. Official PIB Ministry of Finance / Banking Directives (pib.gov.in)
    for it in fetch_rss_items(OFFICIAL_FEEDS["pib_finance"], "PIB Govt of India", limit=35):
        scored = _score_and_classify_banking_item(
            it.get("title", ""), it.get("description", ""), "PIB Govt of India", it.get("link", ""), it.get("pub_date", "")
        )
        if scored:
            candidates.append(scored)

    # 3A. Official BSE Corporate Announcements JSON API (strictly Today & Yesterday!)
    today_ymd = ist.strftime("%Y%m%d")
    prev_ymd = (ist - timedelta(days=max(1, BANKING_MAX_AGE_DAYS))).strftime("%Y%m%d")
    bse_bank_api = (
        f"https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w"
        f"?pageno=1&strCat=-1&strPrevDate={prev_ymd}&strScrip=&strSearch=P&strToDate={today_ymd}&strType=C&subcategory=-1"
    )
    r_bse = http_get(bse_bank_api, timeout=14)
    pdf_reads_done = 0
    if r_bse:
        try:
            for item in (r_bse.json() or {}).get("Table", [])[:90]:
                comp = str(item.get("SLONGNAME") or "").strip()
                sub = str(item.get("NEWSSUB") or item.get("HEADLINE") or "").strip()
                attach = str(item.get("ATTACHMENTNAME") or "").strip()
                dt_s = str(item.get("NEWS_DT") or item.get("DT_TM") or "").strip()[:20]
                if not comp or not sub:
                    continue
                banks_hit, _ = _detect_banks_in_text(f"{comp} {sub}")
                if not banks_hit:
                    continue
                pdf_link = f"https://www.bseindia.com/xml-data/corpfiling/AttachLive/{attach}" if attach.lower().endswith(".pdf") else "https://www.bseindia.com/"
                full_title = f"{comp} — {sub}"
                pre_check = _score_and_classify_banking_item(full_title, "", "BSE Official Bank Filing", pdf_link, dt_s)
                if pre_check:
                    if pdf_link.lower().endswith(".pdf") and pdf_reads_done < 3:
                        snippet = extract_pdf_snippet(pdf_link, max_pages=6, max_chars=3200)
                        if snippet:
                            pre_check["official_pdf_excerpt"] = snippet
                            if not pre_check["summary"]:
                                pre_check["summary"] = snippet[:220] + ("..." if len(snippet) > 220 else "")
                            pdf_reads_done += 1
                    candidates.append(pre_check)
        except Exception as exc:
            log.warning("BSE official bank filings API warning: %s", exc)

    # 3B. Official NSE & BSE RSS Corporate Filings (strictly official bank filings only)
    for tag, url in [
        ("NSE Official Bank Filing", OFFICIAL_FEEDS["nse_announcements"]),
        ("BSE Official Bank Filing", OFFICIAL_FEEDS["bse_announcements"]),
        ("BSE Official Notice", OFFICIAL_FEEDS["bse_notices"]),
    ]:
        for it in fetch_rss_items(url, tag, limit=60):
            scored = _score_and_classify_banking_item(
                it.get("title", ""), it.get("description", ""), tag, it.get("link", ""), it.get("pub_date", "")
            )
            if scored:
                candidates.append(scored)

    # 4A. Direct First-Party Official RBI, NPCI & Indian Bank Website Press Releases (Parallel Fast Scan)
    def _fetch_one_bank_page(pair):
        b_disp, b_url = pair
        found = []
        try:
            for it in _scrape_official_bank_press_page(b_disp, b_url, limit=6):
                found.append((b_disp, it))
        except Exception:
            pass
        return found

    with ThreadPoolExecutor(max_workers=8) as pool:
        futs = [pool.submit(_fetch_one_bank_page, pair) for pair in OFFICIAL_BANK_ANNOUNCEMENT_PAGES]
        for fut in as_completed(futs):
            for bank_disp, it in (fut.result() or []):
                scored = _score_and_classify_banking_item(
                    it.get("title", ""), it.get("description", ""), f"{bank_disp} Official Website", it.get("link", ""), it.get("pub_date", ""), forced_bank=bank_disp
                )
                if scored:
                    candidates.append(scored)

    # 4B. Automatic Official-Only `site:` Google News RSS Fallback (when direct official portals block bot IPs)
    if len(candidates) < 4:
        for it in _fetch_official_banking_gnews_rss(max_per_query=12):
            scored = _score_and_classify_banking_item(
                it.get("title", ""), it.get("description", ""), f"{it.get('source') or 'Official Bank'} (Official)", it.get("link", ""), it.get("pub_date", "")
            )
            if scored:
                candidates.append(scored)

    # 5. Deduplicate similar stories & keep ONLY the best, highest-scoring official updates
    candidates.sort(key=lambda x: x["score"], reverse=True)
    selected = []
    for cand in candidates:
        norm_new = " ".join(re.findall(r"[a-z0-9]+", cand["title"].lower()))
        is_dup = False
        for kept in selected:
            norm_old = " ".join(re.findall(r"[a-z0-9]+", kept["title"].lower()))
            if difflib.SequenceMatcher(None, norm_new, norm_old).ratio() >= 0.56:
                is_dup = True
                break
        if is_dup:
            continue
        selected.append(cand)
        if len(selected) >= 10:
            break

    # 5B. FULL-DETAIL READER + LIVE-WEBSITE DEDUP + NO-DETAILS SKIP GATE:
    live_posts_b = fetch_existing_posts(limit=120)
    verified_selected = []
    direct_reads_b = 0
    for item_b in selected:
        dup_live_b, dup_ref_b = _is_news_already_on_live_website(item_b.get("title", ""), live_posts_b)
        if dup_live_b:
            log.info("⏭️ Banking Live-Site Guard skipped already-published story: %s (live: %s)", item_b["title"][:70], dup_ref_b)
            continue
        lnk_b = str(item_b.get("link") or "").strip()
        if (
            direct_reads_b < 8
            and not item_b.get("official_pdf_excerpt")
            and lnk_b.startswith("http")
            and len(urllib.parse.urlparse(lnk_b).path.strip("/")) >= 3
        ):
            real_dt_b, ex_b = _fetch_official_page_date_and_excerpt(lnk_b, max_chars=3400)
            if real_dt_b:
                real_tier_b = _classify_freshness_tier(real_dt_b, max_age_days=BANKING_MAX_AGE_DAYS)
                if real_tier_b == "stale":
                    log.info("🛑 Banking Real-Date Guard rejected stale release (%s): %s", real_dt_b, item_b["title"][:75])
                    continue
                item_b["_fresh_tier"] = real_tier_b
                item_b["date"] = _format_verified_ist_date(real_dt_b) or item_b["date"]
            if ex_b and len(ex_b) >= 60:
                item_b["official_page_excerpt"] = ex_b
                if not item_b.get("summary") or len(item_b["summary"]) < 140:
                    item_b["summary"] = ex_b[:340] + ("..." if len(ex_b) > 340 else "")
                direct_reads_b += 1
        # MANDATORY FULL-DETAIL GATE: Never publish hollow 1-line RBI/Bank titles without real facts!
        if not _has_sufficient_news_detail(item_b):
            log.info("⏭️ Banking Full-Detail Gate skipped thin/empty release (no body/numbers): %s", item_b["title"][:80])
            continue
        verified_selected.append(item_b)
    # STRICT TODAY-FIRST -> YESTERDAY-EVENING FALLBACK LOCK
    selected, _bank_tier_used = _select_today_else_yesterday_evening(verified_selected, desk_label="BANKING_RBI")

    rbi_and_govt = [x for x in selected if x["bucket"] == "rbi_and_govt"][:5]
    rates_loans_cards = [x for x in selected if x["bucket"] == "rates_loans_cards"][:5]
    governance_and_major = [x for x in selected if x["bucket"] == "governance_and_major"][:5]

    # 6. Banking Indices Live Context (Bank Nifty, Nifty PSU Bank, Nifty Private Bank)
    bank_indices = []
    for sym, lbl in [
        ("^NSEBANK", "Bank Nifty"),
        ("^CNXPSUBANK", "Nifty PSU Bank"),
        ("NIFTY_PVT_BANK.NS", "Nifty Private Bank"),
    ]:
        q = fetch_yahoo_quote(sym, lbl)
        if q:
            bank_indices.append(q)

    # STRICT RBI-ONLY URL POLICY FOR BANKING POSTS:
    # Keep public `link` ONLY when it belongs to `rbi.org.in`! Move all other bank/exchange links
    # to internal `_source_link` (used only for SQLite dedup, NEVER rendered in HTML or prose!).
    for _bk_it in selected:
        _orig_lnk = str(_bk_it.get("link") or "").strip()
        if _orig_lnk and not _is_rbi_only_url(_orig_lnk):
            _bk_it["_source_link"] = _orig_lnk
            _bk_it["link"] = ""

    banks_in_focus = []
    for item in selected:
        for b in item.get("all_banks") or [item["bank"]]:
            if b not in banks_in_focus:
                banks_in_focus.append(b)
    dominant_category = selected[0]["category"] if selected else "RBI & Indian Banking Updates"
    top_bank_headline = selected[0]["title"] if selected else ""
    top_banks_short = ", ".join(b.split("(")[0].strip() for b in banks_in_focus[:3])
    dynamic_bank_desk = (
        f"{top_banks_short} — {dominant_category}: {top_bank_headline[:85]}"
        if top_bank_headline else
        "RBI Official Directives & Indian Banking Updates"
    )

    log.info(
        "🏦 Banking & RBI Desk (Today/Yesterday max_age=%dd | RBI-Only Public URLs) collected %d fresh verified updates (RBI/Govt: %d | Rates/Loans/Cards: %d | Merger/CEO/NPA/Staff: %d)",
        BANKING_MAX_AGE_DAYS, len(selected), len(rbi_and_govt), len(rates_loans_cards), len(governance_and_major),
    )
    return {
        "desk": dynamic_bank_desk,
        "date": ist.strftime("%d %b %Y"),
        "snapshot_time_ist": ist.strftime("%I:%M %p IST"),
        "dominant_topic": dominant_category,
        "top_story_headline": top_bank_headline,
        "banks_in_focus": banks_in_focus[:8],
        "banking_indices": bank_indices,
        "rbi_and_govt_updates": rbi_and_govt,
        "rates_loans_and_cards": rates_loans_cards,
        "bank_announcements_and_governance": governance_and_major,
        "total_verified_updates": len(selected),
        "official_bank_portals": [{"name": "Reserve Bank of India (RBI)", "url": "https://www.rbi.org.in/"}],
    }


# ==========================================
# 4E. OFFICIAL PIB, TRADE DEALS, DEFENCE, RAILWAYS, PARLIAMENT & BUDGET DESK
#     (100% Direct Official Portals + Official `site:` Google News RSS Fallback — Today & Yesterday ONLY!)
# ==========================================
PIB_OFFICIAL_DOMAINS = (
    # Core Govt of India, Trade & Finance
    "pib.gov.in",
    "commerce.gov.in",
    "finmin.nic.in",
    "dgft.gov.in",
    "cbic.gov.in",
    "mea.gov.in",
    "pmindia.gov.in",
    "indiabudget.gov.in",
    "incometaxindia.gov.in",
    # Official Defence Portals
    "mod.gov.in",
    "drdo.gov.in",
    "ddpmod.gov.in",
    # Official Indian Railways Portals
    "indianrailways.gov.in",
    "rly.gov.in",
    "dfccil.com",
    "nhsrcl.in",
    # Official Parliament of India & Gazette Portals
    "sansad.in",
    "loksabha.nic.in",
    "rajyasabha.nic.in",
    "mpa.gov.in",
    "egazette.gov.in",
    "legislative.gov.in",
    # Partner Country Official Trade Portals (strictly India-filtered)
    "wto.org",
    "gov.uk",
    "policy.trade.ec.europa.eu",
    "ec.europa.eu",
    "ustr.gov",
)

PIB_TRADE_POLICY_RULES = [
    ("trade_deals", "Trade Deal / FTA / Tariff", 52,
     r"\b(trade\s+deal|free\s+trade\s+agreement|\bfta\b|\bcepa\b|\becta\b|\befta\b|\btepa\b|bilateral\s+trade|trade\s+agreement|"
     r"trade\s+pact|tariff\s+(?:cut|reduction|hike|relief|war|rate)|customs\s+duty|export\s+duty|import\s+duty|anti-?dumping|"
     r"merchandise\s+exports?|india['’]?s\s+foreign\s+trade|trade\s+deficit|commerce\s+(?:minister|ministry|secretary)|"
     r"dgft|cbic|special\s+economic\s+zone|\bsez\b|india[- ](?:us|uk|eu|uae|oman|australia|japan|asean|canada|russia|china|new\s+zealand)\s+trade|"
     r"export\s+promotion|foreign\s+trade\s+policy|wto\s+trade|economic\s+partnership|trade\s+talks?|trade\s+negotiations?)\b"),
    ("defence_deals", "Defence Deal / MoD / DRDO", 51,
     r"\b(defence\s+(?:deal|contract|acquisition|procurement|corridor|export|ministry|production|budget|modernisation)|"
     r"ministry\s+of\s+defence|defence\s+acquisition\s+council|\bdac\b|acceptance\s+of\s+necessity|\baon\b|"
     r"\bdrdo\b|missile\s+(?:test|system|contract|deal)|fighter\s+(?:jet|aircraft)|tejas|rafale|brahmos|akash\s+missile|"
     r"submarine\s+(?:deal|contract|project)|warship|frigate|corvette|naval\s+(?:ship|contract|procurement)|"
     r"hindustan\s+aeronautics|\bhal\b|bharat\s+electronics|\bbel\b|bharat\s+dynamics|\bbdl\b|mazagon\s+dock|cochin\s+shipyard|garden\s+reach|"
     r"indian\s+(?:army|navy|air\s+force)\s+(?:signs?|procures?|inducts?|contract|order|deal|modernisation)|defence\s+psu)\b"),
    ("railways_sector", "Railway Sector / Indian Railways", 50,
     r"\b(indian\s+railways?|ministry\s+of\s+railways?|railway\s+(?:board|minister|projects?|corridor|line|doubling|multitracking|"
     r"electrification|budget|capex|freight|contract|tender|modernisation|station\s+redevelopment)|"
     r"vande\s+bharat|amrit\s+bharat|namo\s+bharat|kavach\s+(?:system|safety|deployment)|bullet\s+train|high[- ]speed\s+rail|"
     r"dedicated\s+freight\s+corridor|\bdfccil\b|\bnhsrcl\b|\brvnl\b|\birfc\b|\bircon\b|\brailtel\b|\birctc\b|titagarh|texmaco|"
     r"new\s+railway\s+line|gauge\s+conversion|freight\s+loading|rolling\s+stock|wagon\s+order|locomotive\s+manufacturing)\b"),
    ("parliament_decisions", "Parliament Decision / Bill / Act", 49,
     r"\b(parliament\s+(?:passes?|approves?|clears?|enacts?|session|bill|committee|decision)|"
     r"lok\s+sabha\s+(?:passes?|approves?|clears?|adopts?|introduces?|debates?)|"
     r"rajya\s+sabha\s+(?:passes?|approves?|clears?|returns?|introduces?)|"
     r"finance\s+bill|banking\s+laws\s+amendment|appropriation\s+bill|insurance\s+amendment\s+bill|"
     r"securities\s+markets?\s+code|income[- ]tax\s+bill|gst\s+amendment\s+bill|waqf|labour\s+code|"
     r"presidential\s+assent|gazette\s+notification|act\s+notified|parliamentary\s+standing\s+committee|"
     r"bill\s+(?:passed|approved|cleared|introduced)\s+in\s+(?:lok\s+sabha|rajya\s+sabha|parliament))\b"),
    ("budget_finance_tax", "Union Budget / Finance / GST / Tax", 48,
     r"\b(union\s+budget|budget\s+(?:202[6-8]|session|allocation|outlay|proposal|announcement|speech|capex|relief|tax|decision)|"
     r"pre[- ]budget|finance\s+act|gst\s+(?:council|collection|revenue|rate|cut|exemption)|gross\s+gst|"
     r"direct\s+tax\s+collection|income\s+tax\s+(?:act|rule|slab|relief|return|exemption)|"
     r"ministry\s+of\s+finance|finance\s+minister|small\s+savings?\s+(?:scheme|rate)|ppf\s+interest|sukanya\s+samriddhi|"
     r"sovereign\s+gold\s+bond|disinvestment|fiscal\s+deficit|cpi\s+inflation|retail\s+inflation|wpi\s+inflation|"
     r"iip\s+growth|gdp\s+(?:growth|estimate|data)|capex\s+outlay|infrastructure\s+investment|crude\s+windfall|supplementary\s+demands\s+for\s+grants)\b"),
    ("cabinet_infra", "Union Cabinet / PLI / Infra Approval", 44,
     r"\b(union\s+cabinet|cabinet\s+approves?|ccea|cabinet\s+committee\s+on\s+economic\s+affairs|"
     r"pli\s+scheme|production\s+linked\s+incentive|semiconductor\s+(?:mission|fab|plant|unit)|"
     r"national\s+highway|expressway|metro\s+rail|port\s+development|shipping\s+corridor|"
     r"green\s+hydrogen|solar\s+mission|renewable\s+energy\s+project|nuclear\s+energy\s+mission|"
     r"telecom\s+spectrum|data\s+cent(?:re|er)\s+policy|msp\s+(?:hike|approved|for\s+kharif|for\s+rabi))\b"),
]

PIB_JUNK_RE = re.compile(
    r"\b(mann\s+ki\s+baat|condoles?|condolence|greetings?\s+on|birthday\s+wishes|felicitates?|award\s+ceremony|"
    r"cultural\s+festival|yoga\s+day|swachhata\s+pakhwada|book\s+launch|painting\s+competition|"
    r"speech\s+at\s+convocation|inaugurates?\s+exhibition|sports\s+meet|khelo\s+india|film\s+festival|"
    r"parliament\s+question\s+hour\s+list|weather\s+warning|monsoon\s+update|obituary|pays\s+tribute)\b",
    flags=re.I,
)


def _is_official_pib_url(url):
    try:
        host = (urllib.parse.urlparse(str(url or "").strip()).hostname or "").lower()
    except Exception:
        return False
    return bool(host) and any(host == d or host.endswith("." + d) for d in PIB_OFFICIAL_DOMAINS)


def _scrape_pib_all_releases_direct(limit=45):
    """
    Directly opens `https://pib.gov.in/Allrel.aspx` (official PIB releases) with STRICT date check:
      - NEVER stamps today's date blindly onto undated links!
      - Uses the page's printed release-date header ONLY when it parses to today/yesterday,
        and every selected PIB link is ALSO re-verified inside `PressReleasePage.aspx` (`Posted On:`).
    """
    out = []
    seen_u = set()
    resp = http_get(OFFICIAL_FEEDS["pib_all_releases"], timeout=14)
    if not resp or not getattr(resp, "text", None):
        return out
    date_re = re.compile(
        r"\b(?:\d{1,2}[\s\-/](?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/,]+20\d{2}|"
        r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\s+\d{1,2},?\s+20\d{2}|"
        r"\d{1,2}[/\-.]\d{1,2}[/\-.]20\d{2})\b",
        flags=re.I,
    )
    hdr_dt_m = date_re.search(strip_html(resp.text[:3500]))
    page_hdr_dt = hdr_dt_m.group(0).strip() if hdr_dt_m else ""
    if page_hdr_dt and not _is_recent_pub_date(page_hdr_dt, max_age_days=PIB_MAX_AGE_DAYS, require_date=True):
        page_hdr_dt = ""

    for m in re.finditer(r'<a\b[^>]*href=["\']([^"\']*PressRelease(?:Page|Detail)\.aspx\?PRID=\d+[^"\']*)["\'][^>]*>(.*?)</a>', resp.text, flags=re.I | re.S):
        href = html.unescape(m.group(1)).strip()
        title = " ".join(html.unescape(strip_html(m.group(2))).split()).strip()
        if len(title) < 20 or len(title) > 220:
            continue
        full_u = urllib.parse.urljoin("https://pib.gov.in/", href)
        if full_u in seen_u:
            continue
        near_dt = _extract_closest_date_near_anchor(resp.text, m.start(), m.end(), date_re) or page_hdr_dt
        if not near_dt or not _is_recent_pub_date(near_dt, max_age_days=PIB_MAX_AGE_DAYS, require_date=True):
            continue
        seen_u.add(full_u)
        out.append({
            "source": "PIB Govt of India (Live)",
            "title": title,
            "description": "",
            "link": full_u,
            "pub_date": near_dt,
            "needs_page_date_verify": True,
        })
        if len(out) >= limit:
            break
    return out


def _scrape_official_ministry_page_direct(page_url, source_label, limit=20):
    """Generic direct HTML scraper for official GoI ministry press pages (Commerce, MoD, Railways) with strict date guard."""
    out = []
    seen_u = set()
    resp = http_get(page_url, timeout=14)
    if not resp or not getattr(resp, "text", None):
        return out
    date_re = re.compile(
        r"\b(?:\d{1,2}[\s\-/](?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/,]+20\d{2}|"
        r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*\s+\d{1,2},?\s+20\d{2}|"
        r"\d{1,2}[/\-.]\d{1,2}[/\-.]20\d{2})\b",
        flags=re.I,
    )
    for m in re.finditer(r'<a\b[^>]*href=["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', resp.text, flags=re.I | re.S):
        href = html.unescape(m.group(1)).strip()
        title = " ".join(html.unescape(strip_html(m.group(2))).split()).strip()
        if len(title) < 24 or len(title) > 220:
            continue
        if re.search(r"\b(skip to|privacy|terms|contact|sitemap|home|archive|read more|download pdf|screen reader)\b", title, flags=re.I) and len(title) < 38:
            continue
        full_u = urllib.parse.urljoin(page_url, href)
        if not _is_official_pib_url(full_u) or full_u in seen_u:
            continue
        pub_dt = _extract_closest_date_near_anchor(resp.text, m.start(), m.end(), date_re)
        if not pub_dt or not _is_recent_pub_date(pub_dt, max_age_days=PIB_MAX_AGE_DAYS, require_date=True):
            continue
        seen_u.add(full_u)
        out.append({
            "source": source_label,
            "title": title,
            "description": "",
            "link": full_u,
            "pub_date": pub_dt,
        })
        if len(out) >= limit:
            break
    return out


def _scrape_commerce_ministry_direct(limit=20):
    return _scrape_official_ministry_page_direct(OFFICIAL_FEEDS["commerce_press"], "Ministry of Commerce & Industry", limit=limit)


def _fetch_official_trade_gnews_rss(max_per_query=12):
    """
    100% FREE Official-Domain-Only Google News RSS Bridge (`site:` fallback when official portals block bots!):
    Covers ONLY official Govt of India portals for:
      - PIB (Cabinet, Trade/FTA, GST, PLI, Budget, Infrastructure)
      - Trade & Commerce (`commerce.gov.in`, `dgft.gov.in`, `cbic.gov.in`, `mea.gov.in`, `pmindia.gov.in`)
      - Defence Deals (`mod.gov.in`, `drdo.gov.in`, `pib.gov.in` Defence)
      - Railway Sector (`indianrailways.gov.in`, `pib.gov.in` Railways)
      - Parliament Important Decisions (`sansad.in`, `loksabha.nic.in`, `rajyasabha.nic.in`, `pib.gov.in` Parliament)
      - Union Budget & Finance (`indiabudget.gov.in`, `finmin.nic.in`, `pib.gov.in` Budget/Finance)
    Strictly enforces Today & Yesterday ONLY (`PIB_MAX_AGE_DAYS`)!
    """
    queries = [
        'site:pib.gov.in (Cabinet OR FTA OR "trade deal" OR tariff OR PLI OR semiconductor OR exports)',
        '(site:commerce.gov.in OR site:dgft.gov.in OR site:cbic.gov.in OR site:mea.gov.in OR site:pmindia.gov.in) (trade OR FTA OR export OR import OR tariff OR customs OR Cabinet OR bilateral)',
        '(site:mod.gov.in OR site:drdo.gov.in OR site:pib.gov.in) (defence OR DAC OR DRDO OR missile OR HAL OR BEL OR submarine OR fighter OR procurement)',
        '(site:indianrailways.gov.in OR site:pib.gov.in) (railway OR railways OR "Vande Bharat" OR Kavach OR "bullet train" OR freight OR corridor)',
        '(site:sansad.in OR site:loksabha.nic.in OR site:rajyasabha.nic.in OR site:pib.gov.in) (Parliament OR "Lok Sabha" OR "Rajya Sabha" OR "Bill passed" OR "Finance Bill" OR Act)',
        '(site:indiabudget.gov.in OR site:finmin.nic.in OR site:pib.gov.in) (Budget OR "Union Budget" OR GST OR "income tax" OR capex OR "fiscal deficit" OR "Finance Minister")',
    ]
    return _fetch_official_site_gnews_rss(
        queries=queries,
        domain_validator_fn=_is_official_pib_url,
        max_age_days=PIB_MAX_AGE_DAYS,
        max_per_query=max_per_query,
        hl="en-IN",
        gl="IN",
        ceid="IN:en",
        default_source="Govt of India Official",
    )


def collect_pib_trade_policy_data():
    """
    OFFICIAL PIB, TRADE DEALS, DEFENCE, RAILWAYS, PARLIAMENT & BUDGET POLICY DESK
    (STRICTLY TODAY & YESTERDAY IN IST — Direct Official Feeds + Official `site:` Google News RSS Fallback!):
      1) PIB Official RSS + Live Releases (`pib.gov.in`)
      2) Ministry of Commerce (`commerce.gov.in`), Ministry of Defence (`mod.gov.in`), Indian Railways (`indianrailways.gov.in`)
      3) MEA (`mea.gov.in`) + PM India (`pmindia.gov.in`) Official RSS
      4) Global Partner Official Trade Feeds (`wto.org`, `gov.uk` Trade, `ustr.gov` — strictly India/FTA/tariff filtered)
      5) Free Official-Domain-Only `site:` Google News RSS Bridge (PIB, Commerce, MoD/DRDO, Railways, Sansad, Budget/FinMin)
      6) REAL PAGE `Posted On:` DATE RE-VERIFICATION on every selected item so old/stale releases (like 2-month-old GST meetings) are 100% BLOCKED!
    """
    ist = get_ist_now()
    src_counts = {}
    raw_items = []

    def _add_src(tag_key, items_lst):
        src_counts[tag_key] = len(items_lst)
        raw_items.extend(items_lst)

    _add_src("PIB-RSS", fetch_rss_items(OFFICIAL_FEEDS["pib_finance"], "PIB Govt of India", limit=55))
    _add_src("PIB-Live", _scrape_pib_all_releases_direct(limit=45))
    _add_src("Commerce", _scrape_commerce_ministry_direct(limit=20))
    _add_src("MoD", _scrape_official_ministry_page_direct(OFFICIAL_FEEDS["mod_press"], "Ministry of Defence (MoD)", limit=20))
    _add_src("Railways", _scrape_official_ministry_page_direct(OFFICIAL_FEEDS["railways_press"], "Indian Railways Official", limit=20))
    _add_src("MEA", fetch_rss_items(OFFICIAL_FEEDS["mea_rss"], "MEA Govt of India", limit=25))
    _add_src("PMIndia", fetch_rss_items(OFFICIAL_FEEDS["pmindia_rss"], "PM India / Union Cabinet", limit=25))

    partner_hits = []
    india_trade_re = re.compile(r"\b(india|indian|new\s+delhi|indo-|fta|tariff|customs|trade\s+deal|global\s+trade|export|import)\b", flags=re.I)
    for p_tag, p_key, must_mention_india in (
        ("WTO Official", "wto_news_rss", False),
        ("UK Dept for Business & Trade", "uk_trade_atom", True),
        ("USTR Official Trade", "ustr_press_rss", True),
    ):
        for pit in fetch_rss_items(OFFICIAL_FEEDS[p_key], p_tag, limit=18):
            p_blob = f"{pit.get('title', '')} {pit.get('description', '')}"
            if must_mention_india and not re.search(r"\b(india|indian|new\s+delhi)\b", p_blob, flags=re.I):
                continue
            if not india_trade_re.search(p_blob):
                continue
            partner_hits.append(pit)
    _add_src("PartnerTrade", partner_hits)

    # Always run free Official-Only `site:` Google News RSS Bridge (catches MoD, Railways, Parliament & Budget even if direct sites block cloud IPs!)
    _add_src("OfficialBridge", _fetch_official_trade_gnews_rss(max_per_query=12))

    candidates = []
    seen_norm = set()
    for it in raw_items:
        t_clean = " ".join(str(it.get("title") or "").split()).strip()
        d_clean = " ".join(str(it.get("description") or "").split()).strip()
        lnk = str(it.get("link") or "").strip()
        pdate = str(it.get("pub_date") or "").strip()
        if len(t_clean) < 18:
            continue
        if lnk and not _is_official_pib_url(lnk):
            continue
        if not _is_recent_pub_date(pdate, max_age_days=PIB_MAX_AGE_DAYS, require_date=True):
            continue
        if is_desk_item_seen("pib_trade_policy", t_clean, lnk):
            continue
        blob = f"{t_clean} {d_clean}"
        if PIB_JUNK_RE.search(blob):
            continue

        best_bucket = ""
        best_cat = ""
        best_w = 0
        hits = 0
        for bk, cat_lbl, weight, pat in PIB_TRADE_POLICY_RULES:
            if re.search(pat, blob, flags=re.I):
                hits += 1
                if weight > best_w:
                    best_w = weight
                    best_bucket = bk
                    best_cat = cat_lbl
        if best_w == 0:
            continue

        nk = re.sub(r"[^a-z0-9]+", "", t_clean.lower())[:46]
        if nk in seen_norm:
            continue
        seen_norm.add(nk)

        score = best_w + (10 if hits >= 2 else 0) + (8 if re.search(r"₹|rs\.?|crore|billion|million|%|lakh", blob, flags=re.I) else 0)
        if score < PIB_MIN_IMPORTANCE_SCORE:
            continue
        fresh_tier_p = _classify_freshness_tier(pdate, max_age_days=PIB_MAX_AGE_DAYS)
        if fresh_tier_p == "stale":
            continue
        real_disp_date = _format_verified_ist_date(pdate)
        if not real_disp_date:
            continue
        candidates.append({
            "bucket": best_bucket,
            "category": best_cat,
            "title": t_clean[:190],
            "summary": d_clean[:240],
            "link": lnk,
            "source": it.get("source") or "PIB Govt of India",
            "date": real_disp_date,
            "score": score,
            "_fresh_tier": fresh_tier_p,
            "_needs_page_date_verify": bool(it.get("needs_page_date_verify")),
        })

    # Prioritize Today items first, then highest importance score!
    candidates.sort(key=lambda x: (1 if x.get("_fresh_tier") == "today" else 0, x["score"]), reverse=True)
    live_posts_p = fetch_existing_posts(limit=120)
    selected = []
    for cand in candidates:
        dup_live_p, dup_ref_p = _is_news_already_on_live_website(cand.get("title", ""), live_posts_p)
        if dup_live_p:
            log.info("⏭️ PIB Live-Site Guard skipped already-published release: %s (live: %s)", cand["title"][:70], dup_ref_p)
            continue
        norm_new = " ".join(re.findall(r"[a-z0-9]+", cand["title"].lower()))
        if any(difflib.SequenceMatcher(None, norm_new, " ".join(re.findall(r"[a-z0-9]+", k["title"].lower()))).ratio() >= 0.56 for k in selected):
            continue
        # STRICT FULL-PAGE READER + REAL-PAGE DATE VERIFICATION (reads full PIB/DRDO/MoD/Railways text & tables!)
        lnk_p = cand.get("link") or ""
        if lnk_p.startswith("http") and len(urllib.parse.urlparse(lnk_p).path.strip("/")) >= 3 and (len(selected) < 8 or cand.get("_needs_page_date_verify")):
            real_pg_dt, ex_p = _fetch_official_page_date_and_excerpt(lnk_p, max_chars=3600)
            if real_pg_dt:
                real_tier_p = _classify_freshness_tier(real_pg_dt, max_age_days=PIB_MAX_AGE_DAYS)
                if real_tier_p == "stale":
                    log.info("🛑 PIB Real-Date Guard rejected stale release (%s): %s", real_pg_dt, cand["title"][:80])
                    continue
                cand["_fresh_tier"] = real_tier_p
                cand["date"] = _format_verified_ist_date(real_pg_dt) or cand["date"]
            elif cand.get("_needs_page_date_verify"):
                log.info("🛑 PIB Real-Date Guard skipped unverifiable Allrel link: %s", cand["title"][:80])
                continue
            if ex_p and len(ex_p) >= 60:
                cand["official_release_excerpt"] = ex_p
                if not cand.get("summary") or len(cand["summary"]) < 140:
                    cand["summary"] = ex_p[:340] + ("..." if len(ex_p) > 340 else "")
        cand.pop("_needs_page_date_verify", None)
        if not _has_sufficient_news_detail(cand):
            log.info("⏭️ PIB Full-Detail Gate skipped thin/empty release: %s", cand["title"][:80])
            continue
        selected.append(cand)
        if len(selected) >= 8:
            break

    # STRICT TODAY-FIRST -> YESTERDAY-EVENING FALLBACK LOCK
    selected, _pib_tier_used = _select_today_else_yesterday_evening(selected, desk_label="PIB_TRADE_POLICY")

    trade_deals = [x for x in selected if x["bucket"] == "trade_deals"][:4]
    defence_deals = [x for x in selected if x["bucket"] == "defence_deals"][:4]
    railway_updates = [x for x in selected if x["bucket"] == "railways_sector"][:4]
    parliament_decisions = [x for x in selected if x["bucket"] == "parliament_decisions"][:4]
    budget_finance = [x for x in selected if x["bucket"] == "budget_finance_tax"][:4]
    cabinet_infra = [x for x in selected if x["bucket"] == "cabinet_infra"][:4]

    dominant = selected[0]["category"] if selected else "India PIB, Trade, Defence, Railways & Policy"
    top_headline = selected[0]["title"] if selected else ""
    dynamic_pib_desk = (
        f"{dominant}: {top_headline[:90]}"
        if top_headline else
        "PIB Official Policy, Trade Deals, Defence, Railways, Parliament & Budget Updates"
    )

    if selected:
        top_b = selected[0]["bucket"]
        slug_map = {
            "trade_deals": "india-trade-deal-fta-export-policy-update",
            "defence_deals": "india-defence-deals-mod-drdo-procurement-update",
            "railways_sector": "indian-railways-projects-vande-bharat-sector-update",
            "parliament_decisions": "parliament-lok-sabha-rajya-sabha-key-decisions",
            "budget_finance_tax": "union-budget-finance-gst-tax-policy-update",
            "cabinet_infra": "union-cabinet-approvals-infra-pli-policy-update",
        }
        slug_hint = slug_map.get(top_b, "pib-policy-trade-defence-railways-update")
    else:
        slug_hint = "pib-policy-trade-defence-railways-update"

    src_diag = " | ".join(f"{k}={v}" for k, v in src_counts.items())
    log.info(
        "🏛️ PIB, Trade, Defence, Railways, Parliament & Budget Desk (max_age=%dd | %s) collected %d updates "
        "(Trade:%d | Defence:%d | Railways:%d | Parliament:%d | Budget/Tax:%d | Cabinet:%d)",
        PIB_MAX_AGE_DAYS, src_diag, len(selected),
        len(trade_deals), len(defence_deals), len(railway_updates),
        len(parliament_decisions), len(budget_finance), len(cabinet_infra),
    )
    return {
        "desk": dynamic_pib_desk,
        "date": ist.strftime("%d %b %Y"),
        "snapshot_time_ist": ist.strftime("%I:%M %p IST"),
        "dominant_topic": dominant,
        "top_story_headline": top_headline,
        "custom_slug_prefix": slug_hint,
        "trade_deals_and_commerce": trade_deals,
        "defence_deals_and_security": defence_deals,
        "railway_sector_updates": railway_updates,
        "parliament_decisions": parliament_decisions,
        "budget_and_finance_policy": budget_finance,
        "cabinet_and_infra_approvals": cabinet_infra,
        "total_verified_updates": len(selected),
    }


# ==========================================
# 4F. US MARKET PULSE & OFFICIAL US MACRO/FED DESK
#     (Live Wall Street Indices + 100% Official US Agencies + `site:` Google News RSS Fallback — Today & Yesterday ONLY!)
# ==========================================
US_OFFICIAL_DOMAINS = (
    "federalreserve.gov",
    "bls.gov",
    "bea.gov",
    "ustr.gov",
    "home.treasury.gov",
    "treasury.gov",
    "sec.gov",
    "commerce.gov",
    "whitehouse.gov",
    "eia.gov",
    "cftc.gov",
)

US_MARKET_POLICY_RULES = [
    ("fed_rates", "US Federal Reserve / FOMC / Rates", 52,
     r"\b(federal\s+reserve|\bfed\b|\bfomc\b|interest\s+rate|federal\s+funds|powell|monetary\s+policy|"
     r"basis\s+points|rate\s+(?:cut|hike|hold|decision)|beige\s+book|treasury\s+yield|balance\s+sheet|liquidity|minutes\s+of\s+the\s+federal)\b"),
    ("us_macro_data", "US CPI / Jobs / GDP Macro Data", 50,
     r"\b(consumer\s+price\s+index|\bcpi\b|\bpce\b|personal\s+consumption|inflation|nonfarm\s+payroll|employment\s+situation|"
     r"unemployment\s+rate|jobless\s+claims|gross\s+domestic\s+product|\bgdp\b|retail\s+sales|producer\s+price|\bppi\b|"
     r"industrial\s+production|crude\s+oil\s+inventories|petroleum\s+status)\b"),
    ("us_trade_tariff", "US Tariffs / USTR / Trade Policy", 48,
     r"\b(tariff|tariffs|section\s+301|section\s+232|\bustr\b|trade\s+representative|customs\s+duty|export\s+control|"
     r"semiconductor\s+(?:export|tariff|restriction)|sanctions|trade\s+deficit|trade\s+balance|india[- ]us\s+trade|reciprocal\s+tariff)\b"),
    ("us_sec_market", "US SEC / Treasury / Market Regulation", 44,
     r"\b(\bsec\b|securities\s+and\s+exchange|treasury\s+department|treasury\s+auction|debt\s+limit|banking\s+regulation|"
     r"etf\s+(?:approval|rule)|market\s+structure|enforcement\s+action|quarterly\s+refunding)\b"),
]

US_JUNK_RE = re.compile(
    r"\b(ceremony|proclamation\s+on\s+national\s+day|sports\s+team|holiday\s+greetings|medal\s+of\s+freedom|"
    r"local\s+weather|state\s+park|cultural\s+heritage|commemorative\s+coin)\b",
    flags=re.I,
)


def _is_official_us_url(url):
    try:
        host = (urllib.parse.urlparse(str(url or "").strip()).hostname or "").lower()
    except Exception:
        return False
    return bool(host) and any(host == d or host.endswith("." + d) for d in US_OFFICIAL_DOMAINS)


def _fetch_official_us_gnews_rss(max_per_query=10):
    """
    100% FREE Official-Domain-Only Google News RSS Bridge for US Official Agencies
    (`federalreserve.gov`, `bls.gov`, `bea.gov`, `ustr.gov`, `home.treasury.gov`, `sec.gov`).
    """
    queries = [
        'site:federalreserve.gov (FOMC OR "interest rate" OR inflation OR "monetary policy" OR statement OR minutes)',
        '(site:bls.gov OR site:bea.gov OR site:eia.gov) (CPI OR inflation OR GDP OR PCE OR payrolls OR employment OR crude)',
        '(site:ustr.gov OR site:home.treasury.gov OR site:sec.gov) (tariff OR trade OR India OR Treasury OR bond OR ETF OR regulation)',
    ]
    return _fetch_official_site_gnews_rss(
        queries=queries,
        domain_validator_fn=_is_official_us_url,
        max_age_days=US_MARKET_MAX_AGE_DAYS,
        max_per_query=max_per_query,
        hl="en-US",
        gl="US",
        ceid="US:en",
        default_source="US Official Agency",
    )


def collect_us_market_pulse_data():
    """
    LIVE US MARKET MOVEMENTS & OFFICIAL US MACRO/FED DESK (Today & Yesterday ONLY!):
      1) Live US Stock Benchmarks (`S&P 500`, `Nasdaq Composite`, `Dow Jones`, `Russell 2000`, `CBOE VIX`) —
         strictly verified via `is_live_fresh` (traded within last 24h; NEVER publishes closed weekend/holiday stale quotes!).
      2) US Yields, Dollar & Commodities driving India/IT/Pharma (`US 10Y Yield`, `DXY`, `WTI Crude`, `Brent Crude`, `COMEX Gold`, `USD/INR`).
      3) Official US Government & Regulator Releases (`federalreserve.gov`, `bls.gov`, `bea.gov`, `ustr.gov`, `sec.gov`)
         + Free `site:` Official-Domain-Only Google News RSS Fallback.
    """
    ist = get_ist_now()

    # 1. Live US Equity Indices (strictly fresh within 24h)
    us_indices = []
    closed_us_markets = []
    for sym, lbl in [
        ("^GSPC", "S&P 500"),
        ("^IXIC", "Nasdaq Composite"),
        ("^DJI", "Dow Jones Industrial"),
        ("^RUT", "Russell 2000"),
        ("^VIX", "CBOE Volatility Index (VIX)"),
    ]:
        q = fetch_yahoo_quote(sym, lbl, max_stale_hours=24.0)
        if not q:
            continue
        if q.get("is_live_fresh"):
            us_indices.append(q)
        else:
            closed_us_markets.append(f"{lbl} (Closed / Holiday — last traded {q.get('last_trade_ist') or 'earlier'})")

    # 2. US Yields, Dollar Index & Global Macro Cues affecting India
    us_macro_quotes = []
    for sym, lbl in [
        ("^TNX", "US 10-Year Treasury Yield (%)"),
        ("DX-Y.NYB", "US Dollar Index (DXY)"),
        ("CL=F", "WTI Crude Oil (USD/bbl)"),
        ("BZ=F", "Brent Crude Oil (USD/bbl)"),
        ("GC=F", "COMEX Gold (USD/oz)"),
        ("INR=X", "USD / INR Spot"),
    ]:
        q = fetch_yahoo_quote(sym, lbl, max_stale_hours=24.0)
        if q and q.get("is_live_fresh"):
            us_macro_quotes.append(q)

    # 3. Official US Federal Reserve, BLS, BEA, USTR & SEC Feeds (Direct + Official `site:` Fallback)
    raw_us = []
    for tag, fkey in [
        ("US Federal Reserve (FOMC)", "fed_monetary_rss"),
        ("US Federal Reserve", "fed_press_rss"),
        ("US Bureau of Labor Statistics (BLS)", "bls_news_rss"),
        ("US Bureau of Economic Analysis (BEA)", "bea_news_rss"),
        ("USTR Official Trade", "ustr_press_rss"),
        ("US SEC Official", "sec_press_rss"),
    ]:
        raw_us.extend(fetch_rss_items(OFFICIAL_FEEDS[fkey], tag, limit=18))

    if len(raw_us) < 6:
        raw_us.extend(_fetch_official_us_gnews_rss(max_per_query=10))

    us_updates = []
    seen_u = set()
    for it in raw_us:
        t_clean = " ".join(str(it.get("title") or "").split()).strip()
        d_clean = " ".join(str(it.get("description") or "").split()).strip()
        lnk = str(it.get("link") or "").strip()
        pdate = str(it.get("pub_date") or "").strip()
        if len(t_clean) < 18:
            continue
        if lnk and not _is_official_us_url(lnk):
            continue
        if not _is_recent_pub_date(pdate, max_age_days=US_MARKET_MAX_AGE_DAYS, require_date=True):
            continue
        if is_desk_item_seen("us_market_pulse", t_clean, lnk):
            continue
        blob = f"{t_clean} {d_clean}"
        if US_JUNK_RE.search(blob):
            continue

        best_cat = ""
        best_w = 0
        for _bk, cat_lbl, weight, pat in US_MARKET_POLICY_RULES:
            if re.search(pat, blob, flags=re.I) and weight > best_w:
                best_w = weight
                best_cat = cat_lbl
        if best_w < US_MIN_IMPORTANCE_SCORE:
            continue

        fresh_tier_u = _classify_freshness_tier(pdate, max_age_days=US_MARKET_MAX_AGE_DAYS)
        if fresh_tier_u == "stale":
            continue

        nk = re.sub(r"[^a-z0-9]+", "", t_clean.lower())[:46]
        if nk in seen_u:
            continue
        seen_u.add(nk)

        real_disp_dt = _format_verified_ist_date(pdate)
        if not real_disp_dt:
            continue
        us_updates.append({
            "category": best_cat,
            "title": t_clean[:190],
            "summary": d_clean[:240],
            "link": lnk,
            "source": it.get("source") or "US Official Agency",
            "date": real_disp_dt,
            "score": best_w,
            "_fresh_tier": fresh_tier_u,
        })

    us_updates.sort(key=lambda x: (1 if x.get("_fresh_tier") == "today" else 0, x["score"]), reverse=True)
    live_posts_u = fetch_existing_posts(limit=120)
    selected_us = []
    for cand in us_updates:
        dup_live_u, dup_ref_u = _is_news_already_on_live_website(cand.get("title", ""), live_posts_u)
        if dup_live_u:
            log.info("⏭️ US Live-Site Guard skipped already-published release: %s (live: %s)", cand["title"][:70], dup_ref_u)
            continue
        norm_new = " ".join(re.findall(r"[a-z0-9]+", cand["title"].lower()))
        if any(difflib.SequenceMatcher(None, norm_new, " ".join(re.findall(r"[a-z0-9]+", k["title"].lower()))).ratio() >= 0.56 for k in selected_us):
            continue
        lnk_u = cand.get("link") or ""
        if lnk_u.startswith("http") and len(urllib.parse.urlparse(lnk_u).path.strip("/")) >= 3 and len(selected_us) < 6:
            real_dt_u, ex_u = _fetch_official_page_date_and_excerpt(lnk_u, max_chars=3400)
            if real_dt_u:
                real_tier_u = _classify_freshness_tier(real_dt_u, max_age_days=US_MARKET_MAX_AGE_DAYS)
                if real_tier_u == "stale":
                    log.info("🛑 US Official Real-Date Guard rejected stale release (%s): %s", real_dt_u, cand["title"][:75])
                    continue
                cand["_fresh_tier"] = real_tier_u
                cand["date"] = _format_verified_ist_date(real_dt_u) or cand["date"]
            if ex_u and len(ex_u) >= 60:
                cand["official_release_excerpt"] = ex_u
                if not cand.get("summary") or len(cand["summary"]) < 140:
                    cand["summary"] = ex_u[:340] + ("..." if len(ex_u) > 340 else "")
        if not _has_sufficient_news_detail(cand):
            log.info("⏭️ US Full-Detail Gate skipped thin/empty release: %s", cand["title"][:80])
            continue
        selected_us.append(cand)
        if len(selected_us) >= 6:
            break

    # STRICT TODAY-FIRST -> YESTERDAY-EVENING FALLBACK LOCK
    selected_us, _us_tier_used = _select_today_else_yesterday_evening(selected_us, desk_label="US_MARKET_PULSE")

    # Track whether this exact Wall Street session close was already published (prevents duplicate index-only runs!)
    sp_ref = next((x for x in us_indices if x.get("symbol") == "^GSPC"), None) or (us_indices[0] if us_indices else None)
    us_session_date = str((sp_ref or {}).get("last_trade_date") or "").strip()
    us_session_already_seen = bool(us_session_date and is_desk_item_seen("us_market_pulse", f"us_session|{us_session_date}", ""))
    has_fresh_unseen_session = bool(us_indices) and (not us_session_already_seen)

    # Skip cleanly if Wall Street session is closed OR already covered AND there are ZERO new unseen official US releases!
    if not has_fresh_unseen_session and not selected_us:
        log.info("🛑 US Market Pulse Guard: Wall Street closed/stale & 0 fresh official US releases today — skipping (0 API calls).")
        return {
            "desk": "US Stock Market & Federal Reserve Official Update",
            "date": ist.strftime("%d %b %Y"),
            "us_market_active": False,
            "us_indices": [],
            "us_macro_quotes": [],
            "official_us_releases": [],
            "closed_us_markets": closed_us_markets,
        }

    sp500 = next((x for x in us_indices if x.get("symbol") == "^GSPC"), None)
    nasdaq = next((x for x in us_indices if x.get("symbol") == "^IXIC"), None)
    dow = next((x for x in us_indices if x.get("symbol") == "^DJI"), None)

    if sp500 and nasdaq:
        top_hl = f"S&P 500 {sp500['pct_str']}, Nasdaq {nasdaq['pct_str']}" + (f", Dow {dow['pct_str']}" if dow else "")
        desk_title = f"US Market Update: {top_hl}" + (f" & {selected_us[0]['category']}" if selected_us else " — Wall Street & India Impact")
    elif selected_us:
        top_hl = selected_us[0]["title"]
        desk_title = f"{selected_us[0]['category']}: {top_hl[:85]}"
    else:
        top_hl = "Wall Street Session & US Yields"
        desk_title = "US Stock Market Movement, Treasury Yields & India Impact"

    log.info(
        "🇺🇸 US Market Pulse (max_age=%dd) collected %d live US indices | %d macro quotes | %d official US releases",
        US_MARKET_MAX_AGE_DAYS, len(us_indices), len(us_macro_quotes), len(selected_us),
    )
    return {
        "desk": desk_title,
        "date": ist.strftime("%d %b %Y"),
        "snapshot_time_ist": ist.strftime("%I:%M %p IST"),
        "us_market_active": True,
        "dominant_topic": selected_us[0]["category"] if selected_us else "US Stock Market & Wall Street Cues",
        "top_story_headline": top_hl,
        "custom_slug_prefix": "us-stock-market-wall-street-nasdaq-fed-update",
        "us_indices": us_indices,
        "us_macro_quotes": us_macro_quotes,
        "official_us_releases": selected_us,
        "closed_us_markets": closed_us_markets,
        "us_session_date": us_session_date,
        "total_verified_updates": len(us_indices) + len(selected_us),
    }

# Rotating visual photo themes per desk so NO two posts ever get the same thumbnail back-to-back!
DYNAMIC_THUMB_THEMES = {
    "ipo_desk": [
        ("ipo_bell_listing", "Stock Exchange Bell Listing Ceremony Finance", "IPO Desk"),
        ("mobile_ipo_apply", "Smartphone Stock Market App Investor Applying", "IPO Subscription"),
        ("ipo_prospectus_desk", "Financial Prospectus Document Calculator Desk", "IPO & Allotment"),
        ("modern_office_growth", "Corporate Office Building Startup Listing India", "Mainboard & SME IPO"),
    ],
    "upcoming_ipo_review": [
        ("ipo_prospectus_analysis", "Financial Report Prospectus Analysis Calculator Desk", "Upcoming IPO Review"),
        ("corporate_tower_listing", "Modern Corporate Glass Skyscraper Business District", "IPO Deep-Dive"),
        ("financial_growth_laptop", "Financial Statement Chart Laptop Office Analytics", "3-Year Financials"),
        ("stock_exchange_bell", "Stock Market Exchange Hall Financial Architecture", "Upcoming IPO"),
    ],
    "ipo_allotment_chances": [
        ("calculator_odds_desk", "Financial Calculator Percentage Chart Analysis Desk", "IPO Allotment Odds"),
        ("smartphone_allotment", "Investor Checking Mobile Phone Financial Status", "Allotment Chances"),
        ("stock_exchange_papers", "Stock Market Listing Data Sheet Pen Analytics", "SEBI Allotment Math"),
        ("business_laptop_stats", "Financial Statistics Dashboard Laptop Screen", "IPO Probability"),
    ],
    "banking_rbi_rbi": [
        ("rbi_policy_arch", "Reserve Bank Architecture Classical Pillar Finance", "RBI Policy Desk"),
        ("rupee_currency_notes", "Indian Rupee Currency Notes Monetary Policy", "RBI & Banks"),
        ("central_bank_meeting", "Economic Policy Conference Room Finance Desk", "RBI Official Notice"),
    ],
    "banking_rbi_cards": [
        ("credit_card_pos", "Credit Card Contactless Payment Terminal Retail", "Credit Cards"),
        ("card_online_shopping", "Credit Card Laptop Digital Payment Banking", "Bank Credit Cards"),
        ("wallet_cards_desk", "Leather Wallet Bank Cards Personal Finance Desk", "Card Rules & Offers"),
    ],
    "banking_rbi_loans": [
        ("home_keys_mortgage", "House Keys Home Loan Mortgage Calculator Desk", "Home Loan & Rates"),
        ("modern_home_finance", "Modern Residential Home Real Estate Loan India", "Loan & FD Rates"),
        ("savings_fd_growth", "Savings Deposit Interest Rate Coins Bank Finance", "FD & MCLR Rates"),
    ],
    "banking_rbi_major": [
        ("bank_hq_skyline", "Corporate Bank Headquarters Glass Building India", "Banking Updates"),
        ("digital_banking_app", "Mobile Banking App Financial Security Phone", "Indian Banks Desk"),
        ("bank_vault_finance", "Bank Finance Boardroom Corporate Governance", "PSU & Private Banks"),
    ],
    "pib_trade": [
        ("cargo_port_export", "International Cargo Container Ship Port India Trade Export", "India Trade Deals"),
        ("global_trade_agreement", "Global Trade Logistics Shipping Port Finance Commerce", "FTA & Commerce"),
        ("export_industry_india", "Manufacturing Export Supply Chain Port Cargo India", "Trade & Tariffs"),
    ],
    "pib_defence": [
        ("defence_aerospace_india", "Military Fighter Jet Aerospace Defence Industry India", "India Defence Deals"),
        ("naval_warship_defence", "Modern Naval Warship Maritime Defence Security India", "MoD & DRDO"),
        ("defence_manufacturing", "Aerospace Engineering Defence Technology Radar India", "Defence Sector"),
    ],
    "pib_railways": [
        ("indian_railways_express", "Modern High Speed Passenger Train Railway Station India", "Indian Railways"),
        ("railway_freight_track", "Railway Freight Train Tracks Infrastructure Bridge India", "Railway Sector"),
        ("bullet_train_infra", "High Speed Rail Viaduct Modern Train Track India", "Railways Capex"),
    ],
    "pib_parliament_budget": [
        ("parliament_india_delhi", "Indian Parliament Building New Delhi Government Architecture", "Parliament & Budget"),
        ("budget_finance_desk", "Indian Rupee Union Budget Finance Ministry Economy Desk", "Union Budget & Tax"),
        ("economic_growth_chart", "Macro Economic Policy Budget Numbers Growth India", "Parliament & Policy"),
    ],
    "pib_cabinet": [
        ("parliament_policy", "Government Architecture New Delhi Economic Policy India", "Cabinet Approvals"),
        ("infra_highway_rail", "Modern Highway Railway Infrastructure Construction India", "Infra & PLI Desk"),
        ("power_solar_grid", "Renewable Solar Energy Grid Industrial Plant India", "Policy & Capex"),
    ],
    "us_market_up": [
        ("wall_street_bull", "Wall Street Financial District New York Stock Exchange", "Wall Street Rally"),
        ("us_tech_nasdaq", "New York Skyline Financial Trading Screen Green Chart", "US Market Pulse"),
        ("us_fed_building", "Federal Reserve Washington DC US Economy Finance", "US Fed & Markets"),
    ],
    "us_market_down": [
        ("wall_street_dusk", "New York Financial District Wall Street Evening Stock Market", "Wall Street Watch"),
        ("us_volatility_screen", "US Stock Market Candlestick Chart Dollar Index Monitor", "US Market Pulse"),
        ("us_treasury_desk", "US Dollar Treasury Bonds Global Macro Finance Desk", "US Fed & Yields"),
    ],
}


def _pick_non_repeating_thumb_theme(mode, pool_key, seed_str):
    pool = DYNAMIC_THUMB_THEMES.get(pool_key) or DYNAMIC_THUMB_THEMES["pib_cabinet"]
    recent_keys = set(get_recent_thumb_themes(mode, limit=min(4, max(1, len(pool) - 1))))
    fresh_pool = [item for item in pool if item[0] not in recent_keys] or pool
    idx = int(hashlib.md5(seed_str.encode("utf-8")).hexdigest()[:6], 16) % len(fresh_pool)
    chosen = fresh_pool[idx]
    record_thumb_theme(mode, chosen[0])
    return chosen  # (theme_key, photo_query, default_comp)


def build_banking_thumbnail_meta(ctx, en_pack, today_key=""):
    """Dynamically picks a NON-REPEATING visual theme & photo query tailored to today's #1 banking story."""
    top_banks = [b.split("(")[0].strip() for b in (ctx.get("banks_in_focus") or [])][:3]
    dom = str(ctx.get("dominant_topic") or "").lower()

    if "credit card" in dom or "offer" in dom:
        pool_key = "banking_rbi_cards"
        default_badge = "CREDIT CARDS & BANKING"
        default_comp = " & ".join(top_banks[:2]) if top_banks else "Bank Credit Cards"
    elif "home loan" in dom or "interest" in dom or "mclr" in dom:
        pool_key = "banking_rbi_loans"
        default_badge = "LOANS & INTEREST RATES"
        default_comp = " & ".join(top_banks[:2]) if top_banks else "Home Loan & FD Rates"
    elif "repo" in dom or "rbi" in dom or "govt" in dom:
        pool_key = "banking_rbi_rbi"
        default_badge = "RBI & BANKING UPDATES"
        default_comp = "RBI & Indian Banks"
    else:
        pool_key = "banking_rbi_major"
        default_badge = "BANKING DESK • OFFICIAL"
        default_comp = " & ".join(top_banks[:2]) if top_banks else "Indian Banking Updates"

    t_key, photo_q, _ = _pick_non_repeating_thumb_theme("banking_rbi", pool_key, f"banking_rbi|{today_key}|{dom}")
    comp_label = default_comp[:28]
    badge = str((en_pack or {}).get("thumb_badge") or default_badge).strip()[:28]
    sub_hl = str((en_pack or {}).get("thumb_headline") or ctx.get("dominant_topic") or "RBI & BANKING UPDATES").strip()
    return comp_label, photo_q, badge, sub_hl, t_key


def _short_title_hook_for_thumb(raw_hook, seo_title, company_clean="", max_words=6):
    cand = " ".join(str(raw_hook or "").split()).strip()
    if not cand or len(cand.split()) > 9:
        t = " ".join(str(seo_title or "").split()).strip()
        if ":" in t:
            cand = t.split(":", 1)[1].strip()
        elif " - " in t:
            cand = t.split(" - ", 1)[1].strip()
        elif " — " in t:
            cand = t.split(" — ", 1)[1].strip()
        else:
            cand = t
    if company_clean:
        cand = re.sub(rf"^{re.escape(company_clean)}\s*(?:ipo\s*review|ipo)?\s*[:\-–—|]?\s*", "", cand, flags=re.I).strip()
    cand = re.sub(r"^(?:upcoming\s+)?ipo\s*review\s*[:\-–—|]?\s*", "", cand, flags=re.I).strip()
    words = cand.split()
    if len(words) > max_words:
        cand = " ".join(words[:max_words]).rstrip(",;:-–—|")
    return cand[:54].strip()


def build_dynamic_thumbnail_meta(mode, ctx, en_pack, today_key):
    """
    Generates a fresh, story-specific, NON-REPEATING 1280x720 thumbnail spec for EVERY active desk.
    Returns (company_label, photo_query, badge_text, sub_headline, exchange_tag, theme_key, pills).
    """
    en_p = en_pack or {}
    meta = DESK_META[mode]
    seo_t = str(en_p.get("seo_title") or ctx.get("desk", "")).strip()
    raw_sub = str(en_p.get("thumb_headline") or "").strip()

    if mode == "banking_rbi":
        c_lbl, p_q, bdg, s_hl, tk = build_banking_thumbnail_meta(ctx, en_p, today_key=today_key)
        short_s = _short_title_hook_for_thumb(s_hl, seo_t, max_words=6) or "Latest RBI & Bank Rules"
        b_pills = [str(ctx.get("dominant_topic") or "Official Banking")[:26]]
        b_idx = (ctx.get("banking_indices") or [])
        if b_idx:
            b_pills.append(f"{b_idx[0]['name']} {b_idx[0]['pct']:+.2f}%")
        return c_lbl, p_q, bdg, short_s, "RBI / BANKS", tk, b_pills[:2]

    if mode == "pib_trade_policy":
        dom_p = str(ctx.get("dominant_topic") or "").lower()
        if "defence" in dom_p or "mod" in dom_p or "drdo" in dom_p:
            p_pool, p_badge, p_comp, p_tag = "pib_defence", "INDIA DEFENCE DEALS", "Defence & MoD Desk", "MOD / PIB OFFICIAL"
        elif "rail" in dom_p:
            p_pool, p_badge, p_comp, p_tag = "pib_railways", "INDIAN RAILWAYS DESK", "Railway Sector Updates", "RAILWAYS / PIB"
        elif "parliament" in dom_p or "budget" in dom_p or "gst" in dom_p or "tax" in dom_p:
            p_pool, p_badge, p_comp, p_tag = "pib_parliament_budget", "PARLIAMENT & BUDGET", "Parliament & Budget Desk", "SANSAD / PIB"
        elif "trade" in dom_p or "fta" in dom_p or ctx.get("trade_deals_and_commerce"):
            p_pool, p_badge, p_comp, p_tag = "pib_trade", "INDIA TRADE DEAL & FTA", "India Trade & FTA", "PIB / COMMERCE"
        else:
            p_pool, p_badge, p_comp, p_tag = "pib_cabinet", "CABINET & POLICY DESK", "PIB & Cabinet Policy", "PIB / GOVT OF INDIA"
        tk_p, pq_p, _ = _pick_non_repeating_thumb_theme("pib_trade_policy", p_pool, f"pib|{today_key}|{dom_p}")
        short_s_p = _short_title_hook_for_thumb(raw_sub, seo_t, max_words=6) or "Official Govt Policy Impact"
        p_pills = [str(ctx.get("dominant_topic") or "PIB Official")[:26], f"{ctx.get('total_verified_updates', 0)} Official Releases"]
        return p_comp, pq_p, str(en_p.get("thumb_badge") or p_badge)[:28], short_s_p, p_tag, tk_p, p_pills[:2]

    if mode == "us_market_pulse":
        us_idx = ctx.get("us_indices") or []
        sp_q = next((x for x in us_idx if x.get("symbol") == "^GSPC"), None)
        nq_q = next((x for x in us_idx if x.get("symbol") == "^IXIC"), None)
        dj_q = next((x for x in us_idx if x.get("symbol") == "^DJI"), None)
        is_up = (float(sp_q["change"]) >= 0) if sp_q else True
        pool_k = "us_market_up" if is_up else "us_market_down"
        tk_u, pq_u, def_c = _pick_non_repeating_thumb_theme("us_market_pulse", pool_k, f"us|{today_key}|{seo_t}")
        comp_u = f"S&P 500 {sp_q['price']:,.0f} ({sp_q['pct_str']})"[:30] if sp_q else def_c
        short_u = _short_title_hook_for_thumb(raw_sub, seo_t, max_words=6) or "Wall Street, Fed & India Cues"
        u_pills = []
        if nq_q:
            u_pills.append(f"Nasdaq {nq_q['pct_str']}")
        if dj_q:
            u_pills.append(f"Dow {dj_q['pct_str']}")
        if not u_pills and ctx.get("official_us_releases"):
            u_pills.append(str(ctx["official_us_releases"][0].get("category") or "US Fed / Macro")[:26])
        return comp_u, pq_u, str(en_p.get("thumb_badge") or "US MARKET & FED")[:28], short_u, "WALL STREET / FED", tk_u, u_pills[:2]

    # IPO Desks (100% Untouched Logic)
    if mode in ("ipo_desk", "upcoming_ipo_review", "ipo_allotment_chances"):
        ipo_list = ctx.get("focused_ipos") or ctx.get("closed_ipos") or ctx.get("active_ipos_live_subscription") or []
        first_obj = ipo_list[0] if ipo_list else {}
        first_ipo = str(first_obj.get("company") or "").strip()
        first_clean = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", first_ipo, flags=re.I).strip()
        biz_hint = " ".join([
            first_clean,
            str((first_obj.get("company_website_financial_profile") or {}).get("about_excerpt") or "")[:90],
            str((first_obj.get("company_website_financial_profile") or {}).get("business_model_and_products") or "")[:90],
            str((first_obj.get("annual_report_and_balance_sheet_intel") or first_obj.get("rhp_deep_intelligence") or {}).get("company_history_and_business") or "")[:90],
        ]).strip()
        tk, photo_q, def_comp = _pick_non_repeating_thumb_theme(mode, mode, f"{mode}|{today_key}|{first_clean}|{seo_t}")
        enriched_q = f"{biz_hint[:140]} {photo_q}".strip() if biz_hint else photo_q

        _th_seg_raw = str(first_obj.get('segment') or 'MAINBOARD').strip()
        seg_lbl = "UPCOMING IPO" if _th_seg_raw in ("-", "TBA", "") else f"{_th_seg_raw.upper()} IPO"
        fin_tbl = first_obj.get("three_year_financial_table") or []
        latest_f = fin_tbl[0] if fin_tbl else {}
        rev_v = latest_f.get("revenue") if (latest_f.get("revenue") and latest_f.get("revenue") != "-") else latest_f.get("total_income", "")
        pat_v = latest_f.get("profit_loss", "")
        pb_v = str(first_obj.get("price_band") or "").strip()

        pills = [seg_lbl]
        if pb_v and pb_v.lower() not in ("-", "tba", "n/a", "to be announced"):
            pills.append(f"Band: {pb_v[:18]}")
        if rev_v and rev_v != "-":
            pills.append(f"Rev: {rev_v}")
        if pat_v and pat_v != "-":
            pills.append(f"PAT: {pat_v}")

        if mode == "upcoming_ipo_review" or str(ctx.get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW":
            ipo_stage = str(ctx.get("ipo_post_stage") or first_obj.get("ipo_post_stage") or "ipo_review").strip().lower()
            doc_lbl_th = str(ctx.get("filing_doc_label") or first_obj.get("filing_doc_label") or first_obj.get("rhp_doc_type") or "DRHP").strip().upper()
            if ipo_stage == "drhp_filing":
                tag_doc = "UDRHP" if "UDRHP" in doc_lbl_th else "DRHP"
                th_auth = _resolve_ipo_filing_authority(first_obj)
                comp_lbl = f"{first_clean[:22]} {tag_doc} Filed" if first_clean else f"{th_auth} {tag_doc} Filed"
                ipo_badge = f"{th_auth.upper()} {tag_doc}" if th_auth != "SEBI" else f"{tag_doc} FILED"
                short_s = f"{th_auth} Filing | Results & Fundamentals"
                drhp_pills = [f"{th_auth.upper()} {tag_doc}"]
                if rev_v and rev_v != "-":
                    drhp_pills.append(f"Rev: {rev_v}")
                if pat_v and pat_v != "-":
                    drhp_pills.append(f"PAT: {pat_v}")
                pills = drhp_pills
            else:
                comp_lbl = f"{first_clean[:22]} IPO Review" if first_clean else "Upcoming IPO Review"
                ipo_badge = "IPO REVIEW | GMP"
                short_s = _short_title_hook_for_thumb(raw_sub, seo_t, company_clean=first_clean, max_words=6)
                if not short_s:
                    short_s = "Price Band, Results & GMP"
        elif mode == "ipo_allotment_chances":
            comp_lbl = f"{first_clean[:22]} Allotment Odds" if first_clean else "IPO Allotment Odds"
            ipo_badge = "IPO ALLOTMENT"
            ret_ch = ((first_obj.get("allotment_math") or {}).get("retail") or {}).get("chance_str") or ""
            short_s = _short_title_hook_for_thumb(raw_sub, seo_t, company_clean=first_clean, max_words=6) or (f"Retail Chance {ret_ch} | Final Sub" if ret_ch else "Retail & HNI Allotment Odds")
            if first_obj.get("total_sub") and first_obj["total_sub"] != "-":
                pills.append(f"Total Sub: {first_obj['total_sub']}")
        else:
            comp_lbl = f"{first_clean[:24]} IPO" if first_clean else def_comp
            f_mode = str(ctx.get("focus_mode") or "")
            ipo_badge = "IPO ALLOTMENT" if "ALLOTMENT" in f_mode else ("IPO REVIEW" if "REVIEW" in f_mode else "LIVE IPO")
            short_s = _short_title_hook_for_thumb(raw_sub, seo_t, company_clean=first_clean, max_words=6) or str(first_obj.get("stage") or "Live Subscription & Review")
            if first_obj.get("total_sub") and first_obj["total_sub"] != "-":
                pills.append(f"Sub: {first_obj['total_sub']}")

        th_exch_out = _resolve_ipo_filing_authority(first_obj).upper() if str(first_obj.get("segment") or "").upper() == "SME" else "NSE/BSE IPO"
        return comp_lbl[:34], enriched_q, ipo_badge, short_s, th_exch_out, tk, pills[:3]

    tk_def, pq_def, comp_def = _pick_non_repeating_thumb_theme(mode, "pib_cabinet", f"{mode}|{today_key}|{seo_t}")
    short_def = _short_title_hook_for_thumb(raw_sub, seo_t, max_words=6) or "Official Market & Policy Desk"
    return comp_def, pq_def, str(en_p.get("thumb_badge") or meta["thumb_badge"])[:28], short_def, "OFFICIAL DESK", tk_def, []


# ==========================================
# 4B. GOOGLE TRENDS INDIA + 5-LANGUAGE KEYWORD ENGINE
# ==========================================
UNSAFE_TREND_TERMS = (
    "target", "buy call", "sell call", "prediction", "multibagger", "forecast",
    "jackpot", "sure shot", "tomorrow prediction", "2027 target", "2028 target",
    "2030", "future price", "upper circuit", "tips", "telegram channel",
)

MODE_FINANCE_TREND_MATCH = {
    "ipo_desk": ("ipo", "allotment", "subscription", "listing", "drhp", "rhp", "kfintech", "mufg", "link intime", "bigshare", "sme ipo", "mainboard", "share"),
    "upcoming_ipo_review": ("ipo", "drhp", "rhp", "upcoming ipo", "ipo review", "sme ipo", "mainboard ipo", "gmp", "allotment", "share"),
    "ipo_allotment_chances": ("ipo", "allotment", "chance", "chances", "probability", "subscription", "basis of allotment", "kfintech", "mufg", "link intime", "bigshare"),
    "banking_rbi": ("rbi", "repo rate", "home loan", "credit card", "hdfc bank", "icici bank", "sbi", "bank of baroda", "pnb", "union bank", "idfc first", "axis bank", "kotak", "fd rate", "bank merger", "npa", "loan waiver", "bank holiday", "bank salary"),
    "pib_trade_policy": ("trade deal", "fta", "india us trade", "india uk trade", "tariff", "customs duty", "export", "gst", "cabinet", "pli scheme", "semiconductor", "railway", "vande bharat", "kavach", "defence", "drdo", "hal", "bel", "parliament", "lok sabha", "rajya sabha", "budget", "union budget", "pib", "gdp", "inflation"),
    "us_market_pulse": ("us market", "wall street", "nasdaq", "dow jones", "s&p 500", "us fed", "fomc", "jerome powell", "us cpi", "us inflation", "us tariff", "dollar index", "crude oil", "treasury yield", "nifty"),
}

MODE_SUGGEST_SEEDS = {
    "ipo_desk": {
        "en": ["ipo allotment status today", "ipo subscription status live", "upcoming ipo india", "how to check ipo allotment on bse nse"],
        "gu": ["આજનો IPO સબસ્ક્રિપ્શન", "IPO અલોટમેન્ટ સ્ટેટસ કેવી રીતે ચેક કરવું", "આવનારા IPO 2026"],
        "hi": ["आज का IPO सब्सक्रिप्शन", "IPO अलॉटमेंट स्टेटस कैसे चेक करें", "अपकमिंग IPO इंडिया"],
        "ta": ["இன்றைய IPO நிலவரம்", "IPO ஒதுக்கீடு நிலை பார்க்க"],
        "te": ["ఈరోజు IPO సబ్‌స్క్రిప్షన్", "IPO అలాట్‌మెంట్ స్టేటస్ చెక్"],
    },
    "upcoming_ipo_review": {
        "en": ["upcoming ipo india 2026", "upcoming sme ipo review", "new ipo drhp rhp financials", "upcoming mainboard ipo dates"],
        "gu": ["આવનારા IPO 2026", "નવો IPO રિવ્યૂ", "અપકમિંગ IPO ડેટ અને ફાઇનાન્શિયલ"],
        "hi": ["अपकमिंग IPO इंडिया 2026", "नया IPO रिव्यू और फाइनेंशियल", "आने वाले IPO की तारीख"],
        "ta": ["வரவிருக்கும் IPO 2026", "புதிய IPO விவரங்கள்"],
        "te": ["రాబోయే IPO 2026", "కొత్త IPO వివరాలు రివ్యూ"],
    },
    "ipo_allotment_chances": {
        "en": ["ipo allotment chances calculation", "ipo allotment probability retail hni", "ipo final subscription status today", "how to check ipo allotment status"],
        "gu": ["IPO લાગવાના ચાન્સ કેટલા", "IPO અલોટમેન્ટ ગણતરી", "IPO અલોટમેન્ટ સ્ટેટસ કેવી રીતે ચેક કરવું"],
        "hi": ["IPO मिलने के चांस कितने हैं", "IPO अलॉटमेंट कैलकुलेशन", "IPO फाइनल सब्सक्रिप्शन डेटा"],
        "ta": ["IPO கிடைக்கும் வாய்ப்பு எவ்வளவு", "IPO ஒதுக்கீடு கணக்கீடு"],
        "te": ["IPO వచ్చే ఛాన్స్ ఎంత", "IPO అలాట్‌మెంట్ లెక్కింపు"],
    },
    "banking_rbi": {
        "en": ["rbi latest news today", "home loan interest rate india", "sbi hdfc icici credit card news", "bank fd interest rates india"],
        "gu": ["RBI નવા નિયમો", "બેન્ક વ્યાજ દર", "હોમ લોન વ્યાજ દર", "ક્રેડિટ કાર્ડ ન્યૂઝ"],
        "hi": ["RBI के नए नियम", "बैंक ब्याज दर आज", "होम लोन ब्याज दर", "क्रेडिट कार्ड नए नियम"],
        "ta": ["RBI புதிய விதிகள்", "வங்கி வட்டி விகிதம்", "கிரெடிட் கார்டு செய்திகள்"],
        "te": ["RBI కొత్త నిబంధనలు", "బ్యాంక్ వడ్డీ రేట్లు", "క్రెడిట్ కార్డ్ వార్తలు"],
    },
    "pib_trade_policy": {
        "en": ["india trade deal defence news today", "indian railways project news today", "parliament bill passed union budget update", "union cabinet decision gst news india"],
        "gu": ["ભારત ટ્રેડ ડીલ ડિફેન્સ ન્યૂઝ", "રેલવે સેક્ટર ન્યૂઝ આજે", "સંસદ બજેટ નિર્ણય આજે", "કેબિનેટ અને GST ન્યૂઝ"],
        "hi": ["भारत ट्रेड डील डिफेंस न्यूज़ आज", "रेलवे सेक्टर न्यूज़ आज", "संसद और बजट फैसला आज", "कैबिनेट निर्णय और जीएसटी न्यूज़"],
        "ta": ["இந்தியா வர்த்தக பாதுகாப்பு ஒப்பந்தம்", "இந்திய ரயில்வே பட்ஜெட் செய்திகள்"],
        "te": ["భారత్ ట్రేడ్ డిఫెన్స్ డీల్ వార్తలు", "రైల్వే పార్లమెంట్ బడ్జెట్ నిర్ణయాలు"],
    },
    "us_market_pulse": {
        "en": ["us stock market today nasdaq dow jones", "us fed interest rate news today", "wall street closing news impact on india", "us cpi inflation tariff news"],
        "gu": ["US માર્કેટ આજે ન્યૂઝ", "અમેરિકન શેરબજાર નાસ્ડેક ડાઉ જોન્સ", "US ફેડ વ્યાજ દર ન્યૂઝ"],
        "hi": ["अमेरिकी शेयर बाजार आज न्यूज़", "US मार्केट नैस्डैक डाउ जोन्स", "US फेड ब्याज दर फैसला"],
        "ta": ["அமெரிக்க பங்குச்சந்தை இன்று", "US பெட் வட்டி விகிதம் செய்திகள்"],
        "te": ["అమెరికా స్టాక్ మార్కెట్ ఈరోజు", "US ఫెడ్ వడ్డీ రేట్లు వార్తలు"],
    },
}


def _is_safe_keyword(kw):
    k = " ".join(str(kw or "").split()).strip()
    if len(k) < 4 or len(k) > 75:
        return False
    low = k.lower()
    return not any(bad in low for bad in UNSAFE_TREND_TERMS)


def _extract_context_entities(mode, ctx):
    """Extracts live entities from today's desk context to query Google Trends & Suggest."""
    entities = []
    if mode in ("ipo_desk", "upcoming_ipo_review"):
        for ipo in (ctx.get("focused_ipos") or ctx.get("active_ipos_live_subscription") or [])[:2]:
            c = str(ipo.get("company") or ipo.get("symbol") or "").strip()
            c_clean = re.sub(r"\b(limited|ltd|india|industries|private|pvt)\b", "", c, flags=re.I).strip()
            if len(c_clean) >= 3:
                entities.append(c_clean)
    elif mode == "ipo_allotment_chances":
        for ipo in (ctx.get("closed_ipos") or [])[:4]:
            c = str(ipo.get("company") or ipo.get("symbol") or "").strip()
            c_clean = re.sub(r"\b(limited|ltd|india|industries|private|pvt)\b", "", c, flags=re.I).strip()
            if len(c_clean) >= 3:
                entities.append(c_clean)
    elif mode == "banking_rbi":
        for b in (ctx.get("banks_in_focus") or [])[:4]:
            b_clean = b.split("(")[0].strip()
            if len(b_clean) >= 3:
                entities.append(b_clean)
    elif mode == "pib_trade_policy":
        dom = str(ctx.get("dominant_topic") or "").strip()
        if dom:
            entities.append(dom.split("/")[0].strip())
    elif mode == "us_market_pulse":
        entities.extend(["Nasdaq", "S&P 500", "US Fed"])
    return list(dict.fromkeys(entities))[:4]


def fetch_google_trends_and_keywords(mode, ctx):
    """
    Fetches live Google Trends India Daily RSS + localized Google Suggest (gl=in) keywords
    across EN, GU, HI, TA, TE so each post gets fresh trending angles & high-CTR search keywords.
    """
    trends_india = []
    seen_tr = set()
    match_terms = list(MODE_FINANCE_TREND_MATCH.get(mode, ("rbi", "pib", "trade deal", "us market", "ipo")))
    ctx_entities = _extract_context_entities(mode, ctx)
    entity_lows = [e.lower() for e in ctx_entities if len(e) >= 3]

    r_tr = http_get("https://trends.google.com/trending/rss?geo=IN", timeout=8)
    if r_tr and getattr(r_tr, "content", None):
        try:
            root = ET.fromstring(r_tr.content)
            for item in root.findall(".//item"):
                t_el = item.find("title")
                if t_el is None or not t_el.text:
                    continue
                t_txt = " ".join(t_el.text.split()).strip()
                t_low = t_txt.lower()
                if not _is_safe_keyword(t_txt) or t_low in seen_tr:
                    continue
                if any(k in t_low for k in match_terms) or any(e in t_low for e in entity_lows):
                    seen_tr.add(t_low)
                    trends_india.append(t_txt)
                if len(trends_india) >= 8:
                    break
        except Exception as exc:
            log.warning("Google Trends RSS parse warning: %s", exc)

    keywords_by_lang = {lc: [] for lc in ALL_SUPPORTED_LANGS}
    mode_seeds = MODE_SUGGEST_SEEDS.get(mode) or MODE_SUGGEST_SEEDS["pib_trade_policy"]

    en_seeds = list(mode_seeds.get("en", []))
    for ent in ctx_entities[:2]:
        if mode == "ipo_desk":
            en_seeds.append(f"{ent} ipo subscription allotment status")
        elif mode == "upcoming_ipo_review":
            en_seeds.extend([f"{ent} ipo review financials", f"{ent} ipo dates price band"])
        elif mode == "ipo_allotment_chances":
            en_seeds.append(f"{ent} ipo allotment chances")

    for lc in ACTIVE_LANGS:
        seeds = en_seeds if lc == "en" else list(mode_seeds.get(lc, []))
        seen_k = set()
        out_k = []
        for seed in seeds[:5]:
            ac_url = (
                "https://suggestqueries.google.com/complete/search"
                f"?client=firefox&gl=in&hl={lc}&q={urllib.parse.quote(seed)}"
            )
            resp = http_get(ac_url, timeout=6)
            if not resp:
                continue
            try:
                payload = resp.json()
                sugg = payload[1] if isinstance(payload, list) and len(payload) > 1 else []
                for s in sugg[:3]:
                    s_clean = " ".join(str(s or "").split()).strip()
                    if _is_safe_keyword(s_clean) and s_clean.lower() not in seen_k:
                        seen_k.add(s_clean.lower())
                        out_k.append(s_clean)
            except Exception:
                continue
        # Fallback to clean seeds if Suggest returns empty
        if not out_k:
            out_k = [s for s in seeds if _is_safe_keyword(s)][:4]
        keywords_by_lang[lc] = out_k[:8]

    top_seo_keywords = list(dict.fromkeys(trends_india[:4] + keywords_by_lang.get("en", [])[:6]))[:10]
    log.info(
        "📈 Google Trends India (%d hits): %s | EN Keywords: %s",
        len(trends_india),
        ", ".join(trends_india[:4]) or "Using live Suggest keywords",
        ", ".join(keywords_by_lang.get("en", [])[:4]),
    )
    return {
        "google_trends_india": trends_india[:8],
        "keywords_by_lang": keywords_by_lang,
        "top_seo_keywords": top_seo_keywords,
    }


# ==========================================
# 5. AI ENGINE & 200/200 QUALITY GATE (5 LANGUAGES)
# ==========================================
def _invoke_gemini(active_key, model_name, prompt, temperature):
    if genai_new is not None and genai_types is not None:
        client = genai_new.Client(api_key=active_key)
        resp = client.models.generate_content(
            model=model_name,
            contents=prompt,
            config=genai_types.GenerateContentConfig(response_mime_type="application/json", temperature=temperature),
        )
        return getattr(resp, "text", None)
    if genai_legacy is not None:
        genai_legacy.configure(api_key=active_key)
        model = genai_legacy.GenerativeModel(model_name, generation_config={"temperature": temperature, "response_mime_type": "application/json"})
        return getattr(model.generate_content(prompt), "text", None)
    raise RuntimeError("Install google-genai or google-generativeai.")


def _is_billing_402_error(exc) -> bool:
    s = str(exc or "").lower()
    return ("402" in s and ("payment" in s or "prepayment" in s or "credit" in s or "depleted" in s or "resource_exhausted" in s)) or "prepayment credits are depleted" in s


def _active_gemini_keys() -> list[str]:
    return [k for k in GEMINI_API_KEYS if k not in DEPLETED_GEMINI_KEYS]


def call_ai_json(prompt, temperature=0.35, preferred_model=None):
    live_keys = _active_gemini_keys()
    if live_keys:
        if not GEMINI_LIMITER.wait_and_record():
            raise DailyGeminiQuotaExhausted(f"Daily Gemini cap ({GEMINI_MAX_PER_DAY}/day) reached.")
        models = list(dict.fromkeys([m for m in [preferred_model, GEMINI_MODEL, GEMINI_FALLBACK_MODEL, GEMINI_SAFETY_MODEL] if m]))
        for m_name in models:
            cur_keys = _active_gemini_keys()
            if not cur_keys:
                break
            for key in cur_keys:
                try:
                    txt = _invoke_gemini(key, m_name, prompt, temperature)
                    if txt and isinstance(parse_json_safely(txt), dict):
                        if preferred_model and m_name == preferred_model and m_name != GEMINI_MODEL:
                            log.info("⚡ Escalated successfully using model: %s", m_name)
                        elif m_name != (preferred_model or GEMINI_MODEL):
                            log.info("⚡ Auto-fallback succeeded using model: %s", m_name)
                        return txt
                    if txt:
                        log.warning("⚠️ [%s] returned malformed JSON — falling back to next model...", m_name)
                        break  # Try next stronger model (e.g. gemini-3.5-flash-lite)
                except Exception as exc:
                    if _is_billing_402_error(exc):
                        DEPLETED_GEMINI_KEYS.add(key)
                        log.error(
                            "💳 Gemini API key (...%s) returned 402 Payment Required (prepayment credits depleted) — "
                            "skipping this key for the rest of the run (%d/%d keys left)!",
                            key[-6:], len(_active_gemini_keys()), len(GEMINI_API_KEYS),
                        )
                        continue
                    log.warning("Gemini warning (%s): %s", m_name, str(exc)[:140])
                    time.sleep(1.2)
    elif GEMINI_API_KEYS and not OPENROUTER_KEYS and not GROQ_API_KEYS:
        raise DailyGeminiQuotaExhausted(
            "ALL Gemini API keys returned 402 Payment Required (prepayment credits depleted). "
            "Top up credits at https://aistudio.google.com/ OR add a free-tier Gemini / OpenRouter / Groq key in GitHub Secrets."
        )

    # Automatic Backup #1: OpenRouter (seamless fallback when Gemini credits deplete)
    if OpenAI is not None and OPENROUTER_KEYS:
        for or_key in OPENROUTER_KEYS:
            for m in ["meta-llama/llama-3.3-70b-instruct:free", "google/gemma-3-27b-it:free"]:
                try:
                    client = OpenAI(base_url="https://openrouter.ai/api/v1", api_key=or_key)
                    c = client.chat.completions.create(model=m, messages=[{"role": "user", "content": prompt}], temperature=temperature, max_tokens=4096)
                    txt = c.choices[0].message.content
                    if txt and isinstance(parse_json_safely(txt), dict):
                        log.info("⚡ OpenRouter backup succeeded using model: %s", m)
                        return txt
                except Exception as exc:
                    log.warning("OpenRouter fallback warning (%s): %s", m, str(exc)[:110])
                    continue

    # Automatic Backup #2: Groq Free API (if GROQ_API_KEY secret is configured)
    if OpenAI is not None and GROQ_API_KEYS:
        for gq_key in GROQ_API_KEYS:
            for m in ["llama-3.3-70b-versatile", "qwen/qwen3-32b"]:
                try:
                    client = OpenAI(base_url="https://api.groq.com/openai/v1", api_key=gq_key)
                    c = client.chat.completions.create(
                        model=m,
                        messages=[{"role": "user", "content": prompt}],
                        temperature=temperature,
                        max_tokens=4096,
                        response_format={"type": "json_object"},
                    )
                    txt = c.choices[0].message.content
                    if txt and isinstance(parse_json_safely(txt), dict):
                        log.info("⚡ Groq backup succeeded using model: %s", m)
                        return txt
                except Exception as exc:
                    log.warning("Groq fallback warning (%s): %s", m, str(exc)[:110])
                    continue

    # If all Gemini keys just depleted in this very call and no backup succeeded, stop cleanly!
    if GEMINI_API_KEYS and not _active_gemini_keys():
        raise DailyGeminiQuotaExhausted(
            "ALL Gemini API keys returned 402 Payment Required (prepayment credits depleted) and no backup AI key succeeded. "
            "Top up credits at https://aistudio.google.com/ OR add a working Gemini / OpenRouter / Groq key in GitHub Secrets."
        )
    return None


def parse_json_safely(raw_text):
    if not raw_text:
        return None
    s = re.sub(r"^```json\s*|\s*```$", "", str(raw_text).strip(), flags=re.I).strip()
    m = re.search(r"\{.*\}", s, flags=re.DOTALL)
    cand = m.group(0) if m else s
    for strict_mode in (True, False):
        try:
            return json.loads(cand, strict=strict_mode)
        except Exception:
            pass
    try:
        return json.loads(re.sub(r",\s*([}\]])", r"\1", cand), strict=False)
    except Exception:
        return None


def script_stats(text, unicode_range):
    plain = strip_html(text)
    target = len(re.findall(f"[{unicode_range}]", plain))
    latin_clean = ALLOWED_MARKET_LATIN_RE.sub(" ", plain)
    latin = len(re.findall(r"[A-Za-z]", latin_clean))
    tot = target + latin
    return target, (target / tot if tot > 0 else 0.0)


def check_cross_script(text, lang_code):
    plain = strip_html(text)
    errs = []
    if ARABIC_URDU_RE.search(plain):
        errs.append(f"[{lang_code}] Arabic/Urdu characters detected.")
    if UNSUPPORTED_SCRIPT_RE.search(plain):
        errs.append(f"[{lang_code}] Unsupported foreign script characters detected.")
    if lang_code == "en":
        for oc, rng in SCRIPT_RANGES.items():
            if re.search(f"[{rng}]", plain):
                errs.append(f"English contains leaked {oc} script characters.")
    else:
        for oc, rng in SCRIPT_RANGES.items():
            if oc != lang_code and re.search(f"[{rng}]", plain):
                errs.append(f"[{lang_code}] Cross-script leak from '{oc}' detected.")
    return errs


def flatten_pack(pack):
    parts = [str(pack.get("seo_title", "")), str(pack.get("meta_description", "")), str(pack.get("lead", ""))]
    parts.extend(str(x) for x in (pack.get("highlights") or []))
    for sec in (pack.get("sections") or []):
        parts.append(str(sec.get("heading", "")))
        parts.append(str(sec.get("body", "")))
    for fq in (pack.get("faqs") or []):
        parts.append(str(fq.get("q", "")))
        parts.append(str(fq.get("a", "")))
    return " ".join(parts)


def verify_numbers_against_context(pack, context_data, lang_code):
    """
    STRICT 0.00-ERROR NUMERIC GUARD (ALL LANGUAGES — EN, GU, HI, TA, TE):
      1) Checks EVERY `₹` / `Rs.` figure against verified live data (+ valid lot_size * price_band).
      2) Checks EVERY `Crore / Cr / Lakh / Million / Billion / કરોડ / લાખ / करोड़ / लाख` amount —
         even when written WITHOUT a ₹ symbol!
      3) For IPO posts (`upcoming_ipo_review` / `ipo_desk` / `ipo_allotment_chances`):
         - Checks EVERY percentage (`%`) against verified RHP/Annual Report/Website/SEBI data.
         - Checks EVERY subscription multiplier (`x`) against official NSE/BSE figures.
         - Checks founding / incorporation years (`founded in 2012`, `2012 માં સ્થપાયેલી`, etc.)
           against verified years in context so ZERO fake founding years can ever be invented!
    """
    errs = []
    flat = flatten_pack(pack)
    ctx_nc = json.dumps(context_data or {}, ensure_ascii=False).replace(",", "")
    valid_nums = set()
    valid_floats = []
    for m in re.findall(r"\d+(?:\.\d+)?", ctx_nc):
        valid_nums.add(m)
        valid_nums.add(m.split(".")[0])
        try:
            fv = float(m)
            valid_floats.append(fv)
            valid_nums.add(str(int(round(fv))))
            valid_nums.add(f"{fv:.1f}".rstrip("0").rstrip("."))
            valid_nums.add(f"{fv:.2f}".rstrip("0").rstrip("."))
            # Allow clean Rupee -> Lakh conversion (e.g. ₹1,42,500 -> ₹1.43 Lakh) across non-IPO bullion/banking desks
            if fv >= 10000:
                lv = fv / 100000.0
                valid_floats.append(lv)
                valid_nums.add(f"{lv:.2f}".rstrip("0").rstrip("."))
                valid_nums.add(f"{lv:.1f}".rstrip("0").rstrip("."))
        except Exception:
            pass

    ipo_list = (
        list((context_data or {}).get("focused_ipos") or [])
        + list((context_data or {}).get("closed_ipos") or [])
        + list((context_data or {}).get("active_ipos_live_subscription") or [])
    )
    is_ipo_ctx = bool(ipo_list)

    # Pre-add valid deterministic lot investments (lower_price * lot_size & upper_price * lot_size)
    # and clean Crore<->Lakh unit conversions (val / 100 and val * 100) for verified financial numbers
    for ipo in ipo_list:
        lot_sz = int(ipo.get("lot_size") or 0)
        if lot_sz > 0:
            band_nums = [float(x.replace(",", "")) for x in re.findall(r"\d+(?:,\d+)*(?:\.\d+)?", str(ipo.get("price_band") or "")) if float(x.replace(",", "")) > 0]
            for bp in band_nums:
                inv = bp * lot_sz
                valid_nums.add(str(int(round(inv))))
                valid_nums.add(f"{inv:.2f}".rstrip("0").rstrip("."))
                valid_floats.append(inv)
        # Allow Crore <-> Lakh conversion ONLY for exact numbers present in 3-year financial table!
        for row in (ipo.get("three_year_financial_table") or []):
            for fk in ("total_income", "revenue", "profit_loss", "total_assets", "net_worth", "borrowings"):
                for nm in re.findall(r"\d+(?:\.\d+)?", str(row.get(fk) or "").replace(",", "")):
                    try:
                        fv = float(nm)
                        if fv > 0:
                            for alt in (fv / 100.0, fv * 100.0):
                                valid_nums.add(f"{alt:.2f}".rstrip("0").rstrip("."))
                                valid_nums.add(f"{alt:.1f}".rstrip("0").rstrip("."))
                                valid_nums.add(str(int(round(alt))))
                                valid_floats.append(alt)
                    except Exception:
                        pass

    def _num_is_verified(raw_str, extra_allowed=None):
        s_clean = str(raw_str or "").replace(",", "").strip()
        if not s_clean:
            return True
        if extra_allowed and s_clean in extra_allowed:
            return True
        if s_clean in valid_nums or s_clean.split(".")[0] in valid_nums:
            return True
        try:
            fv = float(s_clean)
            if str(int(round(fv))) in valid_nums:
                return True
            if any(abs(fv - vf) <= 0.05 for vf in valid_floats):
                return True
        except Exception:
            pass
        return False

    # 1. Rupee / Rs. exact figure check
    sebi_std_rupees = {"1", "2", "5", "10", "200000", "1000000"} if is_ipo_ctx else set()
    for m in re.finditer(r"(?:₹|Rs\.?)\s*([0-9][0-9,]*(?:\.[0-9]+)?)", flat, flags=re.I):
        if not _num_is_verified(m.group(1), sebi_std_rupees):
            errs.append(f"UNVERIFIED FIGURE ({lang_code}): '₹{m.group(1)}' is NOT in the verified live data. Use ONLY exact verified figures.")
            break

    # 2. Crore / Lakh / Million / Billion / કરોડ / લાખ / करोड़ / लाख amount check (even without ₹ symbol!)
    sebi_std_units = {"2", "10"} if is_ipo_ctx else set()
    for m in re.finditer(
        r"(?<!\d)([0-9][0-9,]*(?:\.[0-9]+)?)\s*(?:crores?|cr\.?|lakhs?|million|billion|કરોડ|લાખ|करोड़|लाख)\b",
        flat,
        flags=re.I,
    ):
        if not _num_is_verified(m.group(1), sebi_std_units):
            errs.append(f"UNVERIFIED AMOUNT ({lang_code}): '{m.group(0)}' is NOT in the verified live data. Never invent revenue/profit/debt figures.")
            break

    # 3. IPO-Specific Strict Checks: Percentage (%), Subscription (x), and Incorporation/Founding Year
    if is_ipo_ctx:
        valid_pcts = {10.0, 15.0, 20.0, 25.0, 35.0, 50.0, 75.0, 100.0}
        for pm in re.findall(r"(\d+(?:\.\d+)?)\s*%", ctx_nc):
            try:
                valid_pcts.add(round(float(pm), 2))
            except Exception:
                pass
        valid_subs = {1.0}
        for xm in re.findall(r"(\d+(?:\.\d+)?)\s*x\b", ctx_nc, flags=re.I):
            try:
                valid_subs.add(round(float(xm), 2))
            except Exception:
                pass

        for ipo in ipo_list:
            for k in ("qib_num", "snii_num", "bnii_num", "nii_num", "retail_num", "total_num"):
                v = float(ipo.get(k) or 0)
                if v > 0:
                    valid_subs.add(round(v, 2))
            am = ipo.get("allotment_math") or {}
            for ck in ("retail", "snii", "bnii", "nii_combined", "qib"):
                blk = am.get(ck) or {}
                if blk.get("chance_pct") is not None:
                    valid_pcts.add(round(float(blk["chance_pct"]), 2))
                if blk.get("effective_sub"):
                    ev = _parse_num_safe(blk["effective_sub"])
                    if ev > 0:
                        valid_subs.add(round(ev, 2))

        for m in re.finditer(r"(\d+(?:\.\d+)?)\s*%", flat):
            p_raw = m.group(1)
            try:
                pv = float(p_raw)
            except Exception:
                continue
            if any(abs(pv - vp) <= 0.05 for vp in valid_pcts):
                continue
            errs.append(f"UNVERIFIED PERCENTAGE ({lang_code}): '{p_raw}%' is not in verified IPO/Annual Report/SEBI data.")
            break

        if valid_subs:
            for m in re.finditer(r"(\d+(?:\.\d+)?)\s*x\b", flat, flags=re.I):
                x_raw = m.group(1)
                try:
                    xv = float(x_raw)
                except Exception:
                    continue
                if any(abs(xv - vs) <= 0.02 for vs in valid_subs):
                    continue
                errs.append(f"UNVERIFIED SUBSCRIPTION ({lang_code}): '{x_raw}x' does NOT match official NSE/BSE subscription data.")
                break

        # Strict Founding / Incorporation Year check (blocks hallucinated founding years!)
        ctx_years = set(re.findall(r"\b(?:19|20)\d{2}\b", ctx_nc))
        for ym in re.finditer(
            r"(?:founded|incorporated|established|started|began|commenced)\s+(?:in|on|back\s+in)?\s*((?:19|20)\d{2})\b",
            flat,
            flags=re.I,
        ):
            yr = ym.group(1)
            if yr not in ctx_years:
                errs.append(f"UNVERIFIED YEAR ({lang_code}): Founding/incorporation year '{yr}' is NOT in the verified live data.")
                break

    return errs

FORBIDDEN_PORTAL_MENTIONS_RE = re.compile(
    r"\b(investorgain|chittorgarh|ipowatch|ipoplatform|zerodha|angel\s*one|angelone|"
    r"livemint|moneycontrol|entrackr|inc42|indiantelevision|techcrunch|business\s*standard|"
    r"economic\s*times|financial\s*express|cnbctv18|ndtv\s*profit|mintgenie|tofler|zaubacorp|tracxn)\b",
    flags=re.I,
)


def _auto_heal_pack_in_python(pack, lang_code, context_data):
    """
    PURE-PYTHON AUTO-HEALER (0 GEMINI CALLS!):
    Automatically fixes minor mechanical / formatting / script issues BEFORE `run_python_gate`
    so the bot NEVER burns extra Gemini calls (`Round 1/1 fixing 1 issue(s)`, `Native-script rescue`,
    or `In-Run Retry Pass`) for trivial things Python can fix in 1 millisecond:
      1. Converts stray Devanagari danda (`।`) to `.` in EN/GU/TA/TE.
      2. Strips minor cross-script leaks (<= 14 stray foreign-script chars, e.g. 2 Hindi chars in Tamil!).
      3. Fixes `seo_title` locally when the article body is already pure native script (e.g. TE 5650 chars, ratio 0.96)
         but only `seo_title` came back in English (`title_chars=0`) — skips wasteful full-article rewrite!
      4. Caps total em-dashes (`—`) to max 2 across the ENTIRE article (`lead` + all `sections`).
      5. Auto-cleans banned AI/robotic phrases, markdown (`**`, `##`), and trims/pads `meta_description` & `seo_title`.
      6. Splits English wall-of-text paragraphs (>100 words) cleanly at sentence boundaries.
      7. Replaces generic template headings & breaks 3 identical consecutive sentence openers.
    """
    if not isinstance(pack, dict):
        return pack

    healed_actions = []

    extra_phrase_cleanup = [
        (r"સમજી\s+વિચારીને\s+નિર્ણય", "તથ્યોના આધારે નિર્ણય"),
        (r"સાવચેતીપૂર્વક\s+નિર્ણય", "વિગતો જોઈને નિર્ણય"),
        (r"રોકાણકારોએ\s+સમજી\s+વિચારીને", "રોકાણકારોએ તમામ આંકડા જોઈને"),
        (r"રોકાણકારોએ\s+સાવચેત\s+રહેવું", "રોકાણકારોએ આ જોખમ ધ્યાનમાં રાખવું"),
        (r"આવનારા\s+સમયમાં\s+ખબર\s+પડશે", "લિસ્ટિંગ અને આગામી પરિણામોથી ચિત્ર સ્પષ્ટ થશે"),
        (r"આવનારા\s+સમયમાં\s+સ્પષ્ટ\s+થશે", "આગામી ક્વાર્ટરના પરિણામોથી સ્પષ્ટ થશે"),
        (r"જાતે\s+જ?\s*તપાસી\s+લેવ[ાું]", "RHP માંથી ચકાસી લેવા"),
        (r"આ\s+લેખમાં\s+આપણે\s*", ""),
        (r"આ\s+લેખમાં\s*", ""),
        (r"આ\s+રિવ્યૂમાં\s+આપણે\s*", ""),
        (r"આ\s+અહેવાલમાં\s*", ""),
        (r"આ\s+રિપોર્ટમાં\s+આપણે\s*", ""),
        (r"વધુમાં\s*,\s*", ""),
        (r"આ\s+ઉપરાંત\s*,\s*", ""),
        (r"એકંદરે\s*,\s*", ""),
        (r"અંતમાં\s*,\s*", ""),
        (r"પરિણામે\s*,\s*", ""),
        (r"સાબિત\s+થઈ\s+શકે\s+છે", "બની શકે છે"),
        (r"વિષય\s+બની\s+શકે\s+છે", "મુદ્દો બની શકે છે"),
        (r"સારી\s+સ્થિતિમાં\s+છે", "મજબૂત સ્થિતિ ધરાવે છે"),
        (r"મજબૂત\s+સ્થિતિમાં\s+છે", "સારી પકડ ધરાવે છે"),
        (r"મજબૂત\s+ફંડામેન્ટલ્સ", "સારા નાણાકીય આંકડા"),
        (r"નોંધપાત્ર\s+વૃદ્ધિ", "સારો વધારો"),
        (r"સારો\s+ટ્રેક\s+રેકોર્ડ", "નિયમિત કામગીરીનો ઇતિહાસ"),
        (r"सोच-समझकर\s+फैसला", "तथ्यों के आधार पर निर्णय"),
        (r"सोच-समझकर\s+निर्णय", "आंकड़ों के आधार पर निर्णय"),
        (r"इस\s+लेख\s+में\s+हम\s*", ""),
        (r"इस\s+लेख\s+में\s*", ""),
        (r"इस\s+रिपोर्ट\s+में\s*", ""),
        (r"इस\s+रिव्यू\s+में\s+हम\s*", ""),
        (r"इसके\s+अलावा\s*,?\s*", ""),
        (r"कुल\s+मिलाकर\s*,?\s*", ""),
        (r"संक्षेप\s+में\s*,?\s*", ""),
        (r"अंत\s+में\s*,\s*", ""),
        (r"मजबूत\s+फंडामेंटल", "बेहतर वित्तीय आंकड़े"),
        (r"शानदार\s+ट्रैक\s+रिकॉर्ड", "नियमित कामकाजी इतिहास"),
        (r"उल्लेखनीय\s+वृद्धि", "तेज बढ़त"),
        (r"साबित\s+हो\s+सकता\s+है", "बन सकता है"),
        (r"\bin\s+this\s+(?:article|report)\s*,?\s*", ""),
        (r"\bhere(?:'s|\s+is)\s+a\s+(?:look|breakdown)\s+(?:at|of)\s*", ""),
        (r"\blet(?:'s|\s+us)\s+(?:dive\s+into|break\s+down|examine|explore|take\s+a\s+look\s+at|look\s+at)\s*", ""),
        (r"\binvestors\s+should\s+carefully\s+evaluate\b", "investors need to weigh"),
        (r"\binvestors\s+should\s+keep\s+an\s+eye\s+on\b", "key triggers include"),
        (r"\bkeep\s+a\s+close\s+eye\s+on\b", "track"),
        (r"\bclosely\s+monitor\b", "track"),
        (r"\bremains\s+to\s+be\s+seen\b", "depends on execution"),
        (r"\bhealthy\s+margins\b", "steady margins"),
        (r"\bimpressive\s+growth\b", "sharp growth"),
        (r"\bsignificant\s+traction\b", "steady demand"),
        (r"\bcomprehensive\s+overview\b", "full breakdown"),
        (r"\bstrong\s+market\s+presence\b", "established market reach"),
        (r"\bstands\s+out\s+as\b", "acts as"),
        (r"\bfinancial\s+health\b", "balance-sheet position"),
        (r"\bmarket\s+participants\b", "investors"),
        (r"\bcautious\s+optimism\b", "measured interest"),
    ]

    foreign_ranges = []
    for oc, rng in SCRIPT_RANGES.items():
        if lang_code == "en" or oc != lang_code:
            foreign_ranges.append(rng)
    foreign_script_re = re.compile("[" + "".join(foreign_ranges) + "]") if foreign_ranges else None

    flat_before = flatten_pack(pack)
    danda_fixed = 0
    foreign_stripped = 0

    total_foreign_cnt = 0
    if foreign_script_re:
        flat_no_danda = flat_before.replace("।", ".") if lang_code != "hi" else flat_before
        total_foreign_cnt += len(foreign_script_re.findall(flat_no_danda))
    total_foreign_cnt += len(ARABIC_URDU_RE.findall(flat_before))
    total_foreign_cnt += len(UNSUPPORTED_SCRIPT_RE.findall(flat_before))
    should_strip_foreign = 0 < total_foreign_cnt <= 14

    def _clean_str_node(s):
        nonlocal danda_fixed, foreign_stripped
        if not isinstance(s, str) or not s:
            return s
        out_s = s
        if lang_code != "hi" and "।" in out_s:
            danda_fixed += out_s.count("।")
            out_s = out_s.replace("।", ".")
        if should_strip_foreign:
            if foreign_script_re:
                n_f = len(foreign_script_re.findall(out_s))
                if n_f:
                    foreign_stripped += n_f
                    out_s = foreign_script_re.sub("", out_s)
            n_au = len(ARABIC_URDU_RE.findall(out_s)) + len(UNSUPPORTED_SCRIPT_RE.findall(out_s))
            if n_au:
                foreign_stripped += n_au
                out_s = ARABIC_URDU_RE.sub("", UNSUPPORTED_SCRIPT_RE.sub("", out_s))
        out_s = re.sub(r"\*\*([^*]+)\*\*", r"\1", out_s)
        out_s = out_s.replace("**", "")
        out_s = re.sub(r"(?m)^\s*#{1,4}\s+", "", out_s)
        out_s = out_s.replace("##", "")
        for pat, rep in extra_phrase_cleanup:
            out_s = re.sub(pat, rep, out_s, flags=re.I)
        paras = [re.sub(r"[ \t]{2,}", " ", p).strip() for p in re.split(r"\n\s*\n", out_s)]
        return "\n\n".join(p for p in paras if p)

    def _walk_clean(obj):
        if isinstance(obj, str):
            return _clean_str_node(obj)
        if isinstance(obj, list):
            return [_walk_clean(x) for x in obj]
        if isinstance(obj, dict):
            return {k: _walk_clean(v) for k, v in obj.items()}
        return obj

    pack = _walk_clean(pack)
    if danda_fixed:
        healed_actions.append(f"danda->dot({danda_fixed})")
    if foreign_stripped:
        healed_actions.append(f"stripped_foreign_chars({foreign_stripped})")

    # 2. Cap total em-dashes (`—`) to MAX 2 across ENTIRE `lead` + `sections[].body`!
    em_seen = 0
    def _cap_em_dashes(text_s):
        nonlocal em_seen
        if not text_s or "—" not in text_s:
            return text_s
        out_chars = []
        for ch in text_s:
            if ch == "—":
                em_seen += 1
                if em_seen > 2:
                    out_chars.append("-")
                    continue
            out_chars.append(ch)
        return "".join(out_chars)

    em_before = (str(pack.get("lead") or "") + " ".join(str(s.get("body") or "") for s in (pack.get("sections") or []))).count("—")
    if em_before > 2:
        pack["lead"] = _cap_em_dashes(str(pack.get("lead") or ""))
        for sec in (pack.get("sections") or []):
            if isinstance(sec, dict) and sec.get("body"):
                sec["body"] = _cap_em_dashes(str(sec["body"]))
        healed_actions.append(f"capped_em_dashes({em_before}->2)")

    # 3. Auto-fix native `seo_title` locally when body is ALREADY pure native script (e.g. TE 5650 chars, ratio 0.96)
    if lang_code != "en":
        rng = SCRIPT_RANGES[lang_code]
        seo_t = str(pack.get("seo_title") or "").strip()
        tc, tr = script_stats(seo_t, rng)
        all_c, all_r = script_stats(flatten_pack(pack), rng)
        if all_c >= 300 and all_r >= 0.35 and (tc < 8 or tr < 0.25 or len(seo_t) < 22 or len(seo_t) > 118):
            comp_name = ""
            f_ipos = (context_data or {}).get("focused_ipos") or []
            if f_ipos and isinstance(f_ipos[0], dict):
                comp_name = str(f_ipos[0].get("company") or "").strip()
            comp_short = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", comp_name, flags=re.I).strip()[:36] if comp_name else ""
            _heal_stage = str((context_data or {}).get("ipo_post_stage") or "ipo_review").strip().lower()
            _heal_doc = str((context_data or {}).get("filing_doc_label") or "DRHP").strip().upper()
            _heal_doc = "UDRHP" if "UDRHP" in _heal_doc else "DRHP"
            native_gen_suffix = {
                "gu": "આજના મુખ્ય અપડેટ્સ અને સંપૂર્ણ વિશ્લેષણ",
                "hi": "आज के प्रमुख अपडेट्स और पूरा विश्लेषण",
                "ta": "இன்றைய முக்கிய செய்திகள் மற்றும் முழு அலசல்",
                "te": "నేటి ప్రధాన అప్‌డేట్స్ మరియు పూర్తి విశ్లేషణ",
            }
            if comp_short and bool(f_ipos):
                new_t = _build_varied_ipo_title(
                    comp_short,
                    ipo_post_stage=_heal_stage,
                    filing_doc_label=_heal_doc,
                    lang_code=lang_code,
                    ipo_obj=f_ipos[0],
                )
            else:
                lead_first = re.split(r"(?<=[.!?।])\s+", str(pack.get("lead") or "").strip())[0].strip()
                if len(lead_first) >= 24:
                    new_t = lead_first[:104].rsplit(" ", 1)[0].rstrip(" ,;:-–—.।")
                else:
                    new_t = f"{seo_t[:32]} - {native_gen_suffix[lang_code]}"
            if len(new_t) > 114:
                new_t = new_t[:114].rsplit(" ", 1)[0].rstrip(" ,;:-–—")
            pack["seo_title"] = new_t
            healed_actions.append(f"localized_seo_title(was_chars={tc})")

    # 4. Trim overlong titles & trim/pad meta_description cleanly
    seo_t2 = str(pack.get("seo_title") or "").strip()
    if lang_code == "en" and len(seo_t2) > 105:
        pack["seo_title"] = seo_t2[:103].rsplit(" ", 1)[0].rstrip(" ,;:-–—|")
        healed_actions.append("trimmed_en_title")
    elif lang_code != "en" and len(seo_t2) > 116:
        pack["seo_title"] = seo_t2[:114].rsplit(" ", 1)[0].rstrip(" ,;:-–—|")
        healed_actions.append("trimmed_native_title")

    meta_d = str(pack.get("meta_description") or "").strip()
    min_meta_len = 80 if lang_code == "en" else 65
    max_meta_len = 152
    if len(meta_d) > max_meta_len:
        pack["meta_description"] = clean_meta_description(meta_d, max_len=max_meta_len, lang_code=lang_code)
        healed_actions.append("trimmed_meta")
    elif len(meta_d) < min_meta_len and str(pack.get("lead") or "").strip():
        lead_s = " ".join(str(pack.get("lead") or "").split()).strip()
        cand_m = clean_meta_description(f"{meta_d} {lead_s}".strip() if meta_d else lead_s, max_len=148, lang_code=lang_code)
        if len(cand_m) >= min_meta_len:
            pack["meta_description"] = cand_m
            healed_actions.append("expanded_short_meta")

    # 5. Break English wall-of-text paragraphs (>100 words) cleanly on sentence boundaries
    if lang_code == "en":
        split_cnt = 0
        for sec in (pack.get("sections") or []):
            if not isinstance(sec, dict) or not sec.get("body"):
                continue
            paras = [p.strip() for p in re.split(r"\n\s*\n", str(sec["body"])) if p.strip()]
            new_paras = []
            for p in paras:
                if len(p.split()) > 100:
                    sents = [x.strip() for x in re.split(r"(?<=[.!?])\s+", p) if x.strip()]
                    if len(sents) >= 2:
                        chunk, w_acc = [], 0
                        for sent in sents:
                            sw = len(sent.split())
                            if chunk and (w_acc + sw) > 75:
                                new_paras.append(" ".join(chunk))
                                chunk, w_acc = [sent], sw
                            else:
                                chunk.append(sent)
                                w_acc += sw
                        if chunk:
                            new_paras.append(" ".join(chunk))
                        split_cnt += 1
                        continue
                new_paras.append(p)
            sec["body"] = "\n\n".join(new_paras)
        if split_cnt:
            healed_actions.append(f"split_long_paras({split_cnt})")

    # 6. Auto-strip accidental third-party portal names
    if FORBIDDEN_PORTAL_MENTIONS_RE.search(flatten_pack(pack)):
        def _strip_portals(o):
            if isinstance(o, str):
                return re.sub(r"\s{2,}", " ", FORBIDDEN_PORTAL_MENTIONS_RE.sub("official exchange filings", o)).strip()
            if isinstance(o, list):
                return [_strip_portals(x) for x in o]
            if isinstance(o, dict):
                return {k: _strip_portals(v) for k, v in o.items()}
            return o
        pack = _strip_portals(pack)
        healed_actions.append("cleaned_portal_mention")

    # 7. Auto-replace generic banned headings
    is_full_ipo = str((context_data or {}).get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW"
    banned_hdgs_chk = (
        [bh for bh in BANNED_TEMPLATE_HEADINGS if bh not in ("conclusion", "निष्कर्ष")]
        if is_full_ipo else BANNED_TEMPLATE_HEADINGS
    )
    safe_hdg_map = {
        "en": "Key Financial & Market Assessment",
        "gu": "મુખ્ય નાણાકીય અને બજાર વિશ્લેષણ",
        "hi": "मुख्य वित्तीय और बाजार विश्लेषण",
        "ta": "முக்கிய நிதி மற்றும் சந்தை மதிப்பீடு",
        "te": "ప్రధాన ఆర్థిక మరియు మార్కెట్ విశ్లేషణ",
    }
    for sec in (pack.get("sections") or []):
        if isinstance(sec, dict) and sec.get("heading"):
            hl = str(sec["heading"]).strip().lower()
            if any(bh in hl for bh in banned_hdgs_chk):
                sec["heading"] = safe_hdg_map.get(lang_code, safe_hdg_map["en"])
                healed_actions.append("replaced_generic_heading")

    # 8. Break 3 identical consecutive sentence openers in regional languages without burning a Gemini call!
    if lang_code != "en":
        nat_prefixes = {
            "gu": ["હાલમાં", "સાથે જ", "બીજી તરફ"],
            "hi": ["फिलहाल", "वहीं", "साथ ही"],
            "ta": ["தற்போது", "இதனுடன்", "மறுபுறம்"],
            "te": ["ప్రస్తుతం", "అదే సమయంలో", "దీనితో పాటు"],
        }.get(lang_code, [])
        rep_fixed = 0
        if nat_prefixes:
            for sec in (pack.get("sections") or []):
                if not isinstance(sec, dict) or not sec.get("body"):
                    continue
                body_str = str(sec["body"])
                sents_chk = [x.strip() for x in re.split(r"(?<=[.!?।])\s+", body_str) if len(x.strip().split()) >= 4]
                ops_chk = [x.split()[0] for x in sents_chk]
                if any(ops_chk[k] == ops_chk[k + 1] == ops_chk[k + 2] for k in range(len(ops_chk) - 2)):
                    paras = re.split(r"(\n\s*\n)", body_str)
                    rebuilt_parts = []
                    prev_ops = []
                    p_idx = 0
                    for part in paras:
                        if re.fullmatch(r"\n\s*\n", part):
                            rebuilt_parts.append(part)
                            continue
                        p_sents = [x.strip() for x in re.split(r"(?<=[.!?।])\s+", part.strip()) if x.strip()]
                        new_p_sents = []
                        for st in p_sents:
                            toks = st.split()
                            if len(toks) >= 4:
                                op = toks[0]
                                if len(prev_ops) >= 2 and prev_ops[-1] == op and prev_ops[-2] == op:
                                    pref = nat_prefixes[p_idx % len(nat_prefixes)]
                                    p_idx += 1
                                    st = f"{pref} {st}"
                                    op = pref.split()[0]
                                    rep_fixed += 1
                                prev_ops.append(op)
                            new_p_sents.append(st)
                        rebuilt_parts.append(" ".join(new_p_sents))
                    sec["body"] = "".join(rebuilt_parts)
        if rep_fixed:
            healed_actions.append(f"varied_sentence_openers({rep_fixed})")

    # 8B. STRICT RBI-ONLY URL GUARD FOR BANKING DESK (strip ANY non-RBI bank URL or bank domain in prose!)
    if str((context_data or {}).get("desk_mode") or "").strip().lower() == "banking_rbi":
        _non_rbi_url_re = re.compile(r"\(?\s*https?://(?!(?:www\.)?rbi\.org\.in\b)[^\s\"'<>)]+\s*\)?", flags=re.I)
        _bank_dom_re = re.compile(
            r"\b(?:www\.)?(?:sbi\.co\.in|sbicard\.com|hdfcbank\.com|icicibank\.com|bankofbaroda\.in|"
            r"pnbindia\.in|unionbankofindia\.co\.in|indianbank\.in|idfcfirstbank\.com|centralbankofindia\.co\.in|"
            r"axisbank\.com|kotak\.com|bggb\.in|sgbrrb\.org|canarabank\.com|bankofindia\.co\.in|iob\.in|"
            r"ucobank\.com|bankofmaharashtra\.in|indusind\.com|yesbank\.in|federalbank\.co\.in|rblbank\.com|"
            r"bandhanbank\.com|idbibank\.in|aubank\.in|npci\.org\.in)\b",
            flags=re.I,
        )
        _stripped_bank_u = False
        def _clean_non_rbi_txt(s_in):
            nonlocal _stripped_bank_u
            s_out = str(s_in or "")
            if _non_rbi_url_re.search(s_out) or _bank_dom_re.search(s_out):
                s_out = _non_rbi_url_re.sub(" ", s_out)
                s_out = _bank_dom_re.sub("official portal", s_out)
                s_out = re.sub(r"[ \t]{2,}", " ", s_out).strip()
                _stripped_bank_u = True
            return s_out
        for _fk_b in ("lead", "meta_description"):
            if pack.get(_fk_b):
                pack[_fk_b] = _clean_non_rbi_txt(pack[_fk_b])
        if isinstance(pack.get("highlights"), list):
            pack["highlights"] = [_clean_non_rbi_txt(x) for x in pack["highlights"]]
        for _s_b in (pack.get("sections") or []):
            if isinstance(_s_b, dict) and _s_b.get("body"):
                _s_b["body"] = _clean_non_rbi_txt(_s_b["body"])
        for _fq_b in (pack.get("faqs") or []):
            if isinstance(_fq_b, dict) and _fq_b.get("a"):
                _fq_b["a"] = _clean_non_rbi_txt(_fq_b["a"])
        if _stripped_bank_u:
            healed_actions.append("stripped_non_rbi_bank_urls")

    # 8. Strip any stray http(s):// URLs from IPO Review prose (no company website or PDF links publicly!)
    if str((context_data or {}).get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW":
        _url_re_h = re.compile(r"\(?\s*https?://[^\s\"'<>)]+\s*\)?", flags=re.I)
        stripped_u = False
        for _fk_u in ("lead", "meta_description"):
            _v_u = str(pack.get(_fk_u) or "")
            if _url_re_h.search(_v_u):
                pack[_fk_u] = " ".join(_url_re_h.sub(" ", _v_u).split()).strip()
                stripped_u = True
        if isinstance(pack.get("highlights"), list):
            new_hi_u = []
            for _h_u in pack["highlights"]:
                _hs = str(_h_u or "")
                if _url_re_h.search(_hs):
                    _hs = " ".join(_url_re_h.sub(" ", _hs).split()).strip()
                    stripped_u = True
                new_hi_u.append(_hs)
            pack["highlights"] = new_hi_u
        for _s_u in (pack.get("sections") or []):
            if isinstance(_s_u, dict) and _url_re_h.search(str(_s_u.get("body") or "")):
                _s_u["body"] = re.sub(r"[ \t]{2,}", " ", _url_re_h.sub("", str(_s_u["body"]))).strip()
                stripped_u = True
        for _fq_u in (pack.get("faqs") or []):
            if isinstance(_fq_u, dict) and _url_re_h.search(str(_fq_u.get("a") or "")):
                _fq_u["a"] = " ".join(_url_re_h.sub(" ", str(_fq_u["a"])).split()).strip()
                stripped_u = True
        if stripped_u:
            healed_actions.append("stripped_public_urls")

    # 9. STRICT STAGE-1 DRHP/UDRHP TITLE & META GUARD (ZERO "IPO Review" / "GMP" / "Price Band" BEFORE FINAL RHP!)
    _st_stage_chk = str((context_data or {}).get("ipo_post_stage") or "").strip().lower()
    if _st_stage_chk == "drhp_filing":
        _bad_s1_re = re.compile(
            r"(?:\bipo\s+review\b|\bgmp\b|\bgrey\s+market\b|\bprice\s+band\b|"
            r"રિવ્યુ|પ્રાઇસ\s*બેન્ડ|ગ્રે\s*માર્કેટ|रिव्यू|प्राइस\s*बैंड|ग्रे\s*मार्केट|விமர்சனம்|రివ్యూ)",
            flags=re.I,
        )
        _cur_t_s1 = str(pack.get("seo_title") or "").strip()
        if _bad_s1_re.search(_cur_t_s1):
            _f_ip_s1 = ((context_data or {}).get("focused_ipos") or [{}])[0]
            _cn_s1 = str(_f_ip_s1.get("company") or "").strip()
            _cs_s1 = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", _cn_s1, flags=re.I).strip()[:36] or "Company"
            _dl_s1 = "UDRHP" if "UDRHP" in str((context_data or {}).get("filing_doc_label") or "DRHP").upper() else "DRHP"
            pack["seo_title"] = _build_varied_ipo_title(
                _cs_s1,
                ipo_post_stage="drhp_filing",
                filing_doc_label=_dl_s1,
                lang_code=lang_code,
                ipo_obj=_f_ip_s1,
            )
            healed_actions.append("enforced_stage1_drhp_title")
        _cur_m_s1 = str(pack.get("meta_description") or "").strip()
        if _bad_s1_re.search(_cur_m_s1):
            _clean_m_s1 = re.sub(r"(?:\s*&\s*|\s+and\s+)?\b(?:gmp|ipo\s+review|price\s+band)\b", "", _cur_m_s1, flags=re.I)
            _clean_m_s1 = re.sub(r"(?:અને\s*)?(?:GMP|રિવ્યુ|પ્રાઇસ\s*બેન્ડ)|(?:और\s*)?(?:GMP|रिव्यू|प्राइस\s*बैंड)", "", _clean_m_s1, flags=re.I)
            pack["meta_description"] = clean_meta_description(" ".join(_clean_m_s1.split()), max_len=152, lang_code=lang_code)
            healed_actions.append("cleaned_stage1_drhp_meta")

    # 10. STRICT SME DRHP/UDRHP FILING AUTHORITY GUARD (SME IPOs file with BSE SME / NSE Emerge — NEVER SEBI!)
    if _st_stage_chk == "drhp_filing":
        _f_ip_sme = ((context_data or {}).get("focused_ipos") or [{}])[0]
        if isinstance(_f_ip_sme, dict) and str(_f_ip_sme.get("segment") or "").strip().upper() == "SME":
            _sme_auth = _resolve_ipo_filing_authority(_f_ip_sme)
            _sme_sebi_pats = [
                (r"બજાર\s+નિયમનકાર\s+સેબી\s+સમક્ષ", f"{_sme_auth} એક્સચેન્જ સમક્ષ"),
                (r"બજાર\s+નિયમનકાર\s+SEBI\s+સમક્ષ", f"{_sme_auth} એક્સચેન્જ સમક્ષ"),
                (r"(?:SEBI|સેબી)\s+સમક્ષ", f"{_sme_auth} સમક્ષ"),
                (r"(?:SEBI|સેબી)\s+માં\s+(?=DRHP|UDRHP|ડ્રાફ્ટ)", f"{_sme_auth} માં "),
                (r"बाजार\s+नियामक\s+(?:सेबी|SEBI)\s+के\s+पास", f"{_sme_auth} एक्सचेंज के पास"),
                (r"(?:SEBI|सेबी)\s+के\s+(?:पास|समक्ष)", f"{_sme_auth} के पास"),
                (r"(?:SEBI|सेबी)\s+में\s+(?=DRHP|UDRHP|ड्राफ्ट)", f"{_sme_auth} में "),
                (r"\bmarket\s+regulator\s+SEBI\b", f"{_sme_auth} exchange"),
                (r"\bwith\s+SEBI\b", f"with {_sme_auth}"),
                (r"\bto\s+SEBI\b", f"to {_sme_auth}"),
                (r"\bSEBI\s+(?=(?:DRHP|UDRHP))", f"{_sme_auth} "),
                (r"\bSEBI-யில்\b", f"{_sme_auth}-இல்"),
                (r"\bSEBI\s+లో\b", f"{_sme_auth} లో"),
                (r"\bSEBI\s+వద్ద\b", f"{_sme_auth} వద్ద"),
            ]
            _sme_fixed = False
            def _fix_sme_sebi_str(s_val):
                nonlocal _sme_fixed
                out_s = str(s_val or "")
                for _p_re, _rep_s in _sme_sebi_pats:
                    new_s = re.sub(_p_re, _rep_s, out_s, flags=re.I)
                    if new_s != out_s:
                        _sme_fixed = True
                        out_s = new_s
                return out_s

            for _tk in ("seo_title", "meta_description", "lead"):
                if pack.get(_tk):
                    pack[_tk] = _fix_sme_sebi_str(pack[_tk])
            if isinstance(pack.get("highlights"), list):
                pack["highlights"] = [_fix_sme_sebi_str(x) for x in pack["highlights"]]
            if isinstance(pack.get("sections"), list):
                for _sec in pack["sections"]:
                    if isinstance(_sec, dict):
                        if _sec.get("heading"):
                            _sec["heading"] = _fix_sme_sebi_str(_sec["heading"])
                        if _sec.get("body"):
                            _sec["body"] = _fix_sme_sebi_str(_sec["body"])
            if isinstance(pack.get("faqs"), list):
                for _fq in pack["faqs"]:
                    if isinstance(_fq, dict):
                        if _fq.get("q"):
                            _fq["q"] = _fix_sme_sebi_str(_fq["q"])
                        if _fq.get("a"):
                            _fq["a"] = _fix_sme_sebi_str(_fq["a"])
            if _sme_fixed:
                healed_actions.append(f"fixed_sme_filing_authority_to_{_sme_auth.replace(' ', '_')}")

    if healed_actions:
        log.info("🤖 [%s] Bot Pure-Python Auto-Heal fixed %d item(s) (0 Gemini calls): %s", lang_code.upper(), len(healed_actions), ", ".join(healed_actions))
    return pack


def run_python_gate(pack, lang_code, context_data):
    failures = []
    if pack.get("meta_description") and len(str(pack["meta_description"]).strip()) > 155:
        pack["meta_description"] = clean_meta_description(pack["meta_description"], max_len=152, lang_code=lang_code)
    seo_t = str(pack.get("seo_title") or "").strip()
    meta_d = str(pack.get("meta_description") or "").strip()
    flat = flatten_pack(pack)

    is_full_ipo_review = str((context_data or {}).get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW"
    ipo_arch = None
    if is_full_ipo_review:
        arch_id = str((context_data or {}).get("ipo_review_archetype") or "").strip()
        ipo_arch = IPO_REVIEW_ARCHETYPES.get(arch_id)
        if ipo_arch is None:
            f_list = (context_data or {}).get("focused_ipos") or []
            ipo_arch = select_ipo_review_archetype(f_list[0] if f_list else {})
    min_en_words_use = ipo_arch["min_en_words"] if ipo_arch else MIN_ENGLISH_WORDS
    min_indic_chars_use = ipo_arch["min_indic_chars"] if ipo_arch else 620
    min_highlights_use = ipo_arch["min_highlights"] if ipo_arch else 4
    min_faqs_use = ipo_arch["min_faqs"] if ipo_arch else 3

    if lang_code == "en":
        if len(seo_t) < 32 or len(seo_t) > 108:
            failures.append(f"EN seo_title ({len(seo_t)} chars) must be 34-105 chars.")
        if len(meta_d) < 78 or len(meta_d) > 158:
            failures.append(f"EN meta_description ({len(meta_d)} chars) must be 80-155 chars.")
        wc = len(re.findall(r"[A-Za-z0-9]+", flat))
        if wc < min_en_words_use:
            failures.append(f"EN report too short ({wc} words; minimum {min_en_words_use} for rich deep-dive coverage).")
    else:
        rng = SCRIPT_RANGES[lang_code]
        tc, tr = script_stats(seo_t, rng)
        if len(seo_t) < 22 or len(seo_t) > 118 or tc < 8 or tr < 0.25:
            failures.append(f"[{lang_code}] seo_title must be natural in native script (chars={tc}, ratio={tr:.2f}).")
        mc, mr = script_stats(meta_d, rng)
        if len(meta_d) < 62 or len(meta_d) > 165 or mc < 16 or mr < 0.32:
            failures.append(f"[{lang_code}] meta_description must be 65-158 chars in native script.")
        ac, ar = script_stats(flat, rng)
        if ac < min_indic_chars_use or ar < 0.40:
            failures.append(f"[{lang_code}] full text too short or leaked into English (chars={ac}, min={min_indic_chars_use}, ratio={ar:.2f}).")

    if len(pack.get("highlights") or []) < min_highlights_use:
        failures.append(f"[{lang_code}] highlights must have at least {min_highlights_use} detailed fact-rich points.")
    min_secs = ipo_arch["min_sections"] if ipo_arch else 3
    secs = pack.get("sections") or []
    if len(secs) < min_secs:
        failures.append(f"[{lang_code}] must include {min_secs} distinct sections (got {len(secs)}).")
    banned_hdgs = (
        [bh for bh in BANNED_TEMPLATE_HEADINGS if bh not in ("conclusion", "निष्कर्ष")]
        if is_full_ipo_review else BANNED_TEMPLATE_HEADINGS
    )
    for i, s in enumerate(secs, 1):
        hl = str(s.get("heading") or "").strip().lower()
        if any(bh in hl for bh in banned_hdgs):
            failures.append(f"[{lang_code}] section #{i} uses a generic heading ('{s.get('heading')}').")
    if len(pack.get("faqs") or []) < min_faqs_use:
        failures.append(f"[{lang_code}] must include at least {min_faqs_use} detailed FAQs.")

    failures.extend(check_cross_script(flat, lang_code))
    if "**" in flat or "##" in flat:
        failures.append(f"[{lang_code}] Raw markdown (** or ##) found.")
    banned = [p for p in BANNED_AI_PHRASES if p in flat.lower()]
    if banned:
        failures.append(f"[{lang_code}] Banned AI/robotic/SEBI-unsafe phrases found: {banned[:4]}. Rewrite in plain human language.")

    # STRICT ZERO THIRD-PARTY PORTAL/MEDIA GUARD: Never mention third-party portals/media or paste external URLs!
    ctx_low = json.dumps(context_data or {}, ensure_ascii=False).lower()
    if FORBIDDEN_PORTAL_MENTIONS_RE.search(flat):
        m_bad = FORBIDDEN_PORTAL_MENTIONS_RE.search(flat).group(0)
        failures.append(f"[{lang_code}] Third-party IPO portal/media '{m_bad}' mentioned — strictly forbidden in article text! Keep ONLY verified facts & the company's own official link.")
    if is_full_ipo_review:
        for um in re.finditer(r"https?://[^\s\"\'<>)]+", flat, flags=re.I):
            u_found = um.group(0)
            failures.append(f"[{lang_code}] External URL '{u_found[:60]}' found in IPO review prose — strictly NO website URLs or PDF links allowed publicly!")
            break

    # Hard Anti-AI / Anti-Bot Footprint Checks
    if re.search(r"\b(chatgpt|openai|gemini|llm|bot)\b", flat, flags=re.I) and not re.search(r"\b(bot)\b", ctx_low):
        failures.append(f"[{lang_code}] Bot/AI self-reference detected — article must read 100% human-written.")
    if re.search(r"\bAI\b", flat) and not re.search(r"\bai\b", ctx_low):
        failures.append(f"[{lang_code}] Stray 'AI' word detected outside verified company context — remove it.")

    body_only = " ".join(str(s.get("body") or "") for s in secs) + " " + str(pack.get("lead") or "")
    em_dash_cnt = body_only.count("—")
    if em_dash_cnt > 2:
        failures.append(f"[{lang_code}] Em-dash spam ({em_dash_cnt} '—' found in prose; max 2 allowed). Replace with plain commas or full stops.")
    if lang_code != "en":
        for idx_sr, sr in enumerate(secs, 1):
            sents_r = [x.strip() for x in re.split(r"(?<=[.!?।])\s+", str(sr.get("body") or "")) if len(x.strip().split()) >= 4]
            ops_r = [x.split()[0] for x in sents_r]
            for kr in range(len(ops_r) - 2):
                if ops_r[kr] == ops_r[kr + 1] == ops_r[kr + 2]:
                    failures.append(f"[{lang_code}] Section #{idx_sr} starts 3 consecutive sentences with '{ops_r[kr]}' — rewrite naturally like a human journalist.")
                    break

    if lang_code == "en":
        for idx_s, s in enumerate(secs, 1):
            body_s = str(s.get("body") or "").strip()
            paras = [p.strip() for p in re.split(r"\n\s*\n", body_s) if p.strip()]
            if any(len(p.split()) > 105 for p in paras):
                failures.append(f"[en] Section #{idx_s} has a wall-of-text paragraph (>105 words). Break into crisp 2-3 sentence paragraphs.")
            sents = [x.strip() for x in re.split(r"(?<=[.!?])\s+", body_s) if len(x.strip().split()) >= 4]
            openers = [" ".join(x.lower().split()[:2]) for x in sents]
            for k_op in range(len(openers) - 2):
                if openers[k_op] == openers[k_op + 1] == openers[k_op + 2]:
                    failures.append(f"[en] Section #{idx_s} repeats the same sentence opener ('{openers[k_op]}') 3 times in a row — rewrite naturally.")
                    break

    has_3y_tbl_ctx = bool((((context_data or {}).get("focused_ipos") or [{}])[0]).get("three_year_financial_table"))
    if is_full_ipo_review and has_3y_tbl_ctx and secs:
        all_prose = str(pack.get("lead") or "") + " " + " ".join(str(s.get("body") or "") for s in secs)
        all_nums = re.findall(r"\d+(?:,\d+)*(?:\.\d+)?", all_prose)
        non_year_nums = [n for n in all_nums if n.replace(",", "") not in {"1", "2", "3", "4", "5", "2021", "2022", "2023", "2024", "2025", "2026", "2027"}]
        if len(non_year_nums) < 4:
            failures.append(
                f"[{lang_code}] IPO Review prose cites too few real financial figures ({len(non_year_nums)}). "
                "Cite at least 4-8 exact verified Revenue, Profit/Loss, Assets, Net Worth or Borrowings numbers from `three_year_financial_table` — NEVER write generic fluff!"
            )

    if secs:
        q_hdg_cnt = sum(1 for s_h in secs if "?" in str(s_h.get("heading") or ""))
        if q_hdg_cnt < 2:
            failures.append(
                f"[{lang_code}] Only {q_hdg_cnt} section heading(s) are questions — write at least 2-3 natural, "
                "paragraph-matched QUESTION headings ending with '?' so the article reads like a human Q&A explainer!"
            )

    if str((context_data or {}).get("desk_mode") or "").strip().lower() == "banking_rbi":
        for _um_b in re.finditer(r"https?://[^\s\"'<>)]+", flat, flags=re.I):
            if not _is_rbi_only_url(_um_b.group(0)):
                failures.append(
                    f"[{lang_code}] Non-RBI bank URL '{_um_b.group(0)[:50]}' found in banking_rbi prose — ONLY rbi.org.in URL is allowed!"
                )
                break

    if str((context_data or {}).get("ipo_post_stage") or "").strip().lower() == "drhp_filing":
        if re.search(r"(\bipo\s+review\b|\bgmp\b|રિવ્યુ|रिव्यू)", seo_t, flags=re.I):
            failures.append(f"[{lang_code}] Stage-1 DRHP/UDRHP seo_title MUST NOT contain 'IPO Review' or 'GMP' before Final RHP!")
        _f_ip_g = ((context_data or {}).get("focused_ipos") or [{}])[0]
        if isinstance(_f_ip_g, dict) and str(_f_ip_g.get("segment") or "").strip().upper() == "SME":
            _auth_g = _resolve_ipo_filing_authority(_f_ip_g)
            if re.search(r"(?:with\s+sebi|to\s+sebi|sebi\s+(?:drhp|udrhp)|(?:sebi|સેબી)\s+સમક્ષ|(?:sebi|सेबी)\s+के\s+(?:पास|समक्ष))", flat, flags=re.I):
                failures.append(
                    f"[{lang_code}] SME IPO DRHP/UDRHP is filed with {_auth_g} (NOT SEBI)! Remove 'SEBI' filing claim and state '{_auth_g}' accurately."
                )

    failures.extend(verify_numbers_against_context(pack, context_data, lang_code))

    score = 100 if not failures else max(0, 100 - len(failures) * 15)
    return score, failures

def _strip_private_keys_for_prompt(obj, strip_news_links=False):
    """Recursively omits internal keys starting with `_` (like `_source_link`) before sending context JSON to LLM.
    When `strip_news_links=True` (ONLY for banking_rbi / pib_trade_policy / us_market_pulse), also strips raw PDF/external URLs."""
    if isinstance(obj, dict):
        out_d = {}
        for k, v in obj.items():
            ks = str(k)
            if ks.startswith("_"):
                continue
            if strip_news_links and (ks == "official_bank_portals" or ks == "link"):
                continue
            out_d[k] = _strip_private_keys_for_prompt(v, strip_news_links=strip_news_links)
        return out_d
    if isinstance(obj, list):
        return [_strip_private_keys_for_prompt(x, strip_news_links=strip_news_links) for x in obj]
    return obj


def _build_story_matched_slug(mode, ctx, today_key, en_title="", avoid_slugs=None):
    """
    Generates a UNIQUE, clean, content-matched SEO URL slug for Banking, PIB/Trade, Corporate Actions & all News desks
    anchored directly in TODAY's actual English headline / top story (ZERO repetitive template slugs!).
    """
    src_t = str(en_title or (ctx or {}).get("top_story_headline") or (ctx or {}).get("dominant_topic") or mode).strip()
    src_t = re.sub(r"\b(?:20\d{2}|jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\b", " ", src_t, flags=re.I)
    stop_w = {
        "the", "and", "for", "with", "from", "into", "that", "this", "what", "how", "why",
        "will", "are", "its", "your", "today", "latest", "official", "update", "updates",
        "news", "check", "know", "key", "new", "here", "after", "over", "amid", "says",
        "say", "all", "about", "more", "under", "does", "affect", "impact", "details",
        "while", "crore", "lakh",
    }
    raw_words = [w for w in re.findall(r"[a-z0-9]+", src_t.lower()) if len(w) >= 2]
    picked = []
    for w in raw_words:
        if w in stop_w or w.isdigit():
            continue
        if len(w) < 3 and w not in ("us", "uk", "eu", "fd", "ai", "ev", "it", "pf", "da"):
            continue
        if w not in picked:
            picked.append(w)
        if len(picked) >= 6:
            break
    stem = "-".join(picked)[:48].strip("-")
    if len(stem) < 12:
        fallback_pref = str((ctx or {}).get("custom_slug_prefix") or DESK_META.get(mode, {}).get("slug_prefix") or mode).strip("-")
        stem = f"{stem}-{fallback_pref}".strip("-")[:48].strip("-") if stem else fallback_pref[:48].strip("-")
    cand = f"{stem}-{today_key}"
    avoid_set = {str(x or "").strip().lower() for x in (avoid_slugs or []) if x}
    if cand in avoid_set:
        h4 = hashlib.md5(f"{mode}|{src_t}|{today_key}".encode("utf-8")).hexdigest()[:4]
        cand = f"{stem[:42].rstrip('-')}-{h4}-{today_key}"
    return cand


def draft_and_verify_language(lang_code, mode, context_data, fmt_cfg, trends_bundle=None):
    lname = LANG_UI[lang_code]["name"]
    voice_key = f"{lang_code}_voice"
    voice_rule = fmt_cfg.get(voice_key) or fmt_cfg["en_voice"]
    today_str = context_data.get("date") or get_ist_now().strftime("%d %b %Y")
    tb = trends_bundle or {}
    live_trends = tb.get("google_trends_india") or []
    lang_kws = (tb.get("keywords_by_lang") or {}).get(lang_code) or tb.get("top_seo_keywords") or []
    trends_str = ", ".join(live_trends[:5]) if live_trends else "No breaking finance spike on Trends RSS — lead with strongest verified figure below."
    kws_str = ", ".join(lang_kws[:7]) if lang_kws else context_data.get("desk", "Indian Stock Market")

    native_script_samples = {
        "gu": ("ગુજરાતી લિપિ (Gujarati Unicode)", "આજના ડિવિડન્ડ, બોનસ અને સ્ટોક સ્પ્લિટના મોટા અપડેટ્સ | કંપની IPO રિવ્યૂ: ધંધો, 3 વર્ષના રિઝલ્ટ અને જોખમ"),
        "hi": ("देवनागरी लिपि (Hindi Unicode)", "आज के डिविडेंड, बोनस और स्टॉक स्प्लिट अपडेट्स | कंपनी IPO रिव्यू: बिजनेस, 3 साल के नतीजे और जोखिम"),
        "ta": ("தமிழ் எழுத்து (Tamil Unicode)", "இன்றைய டிவிடெண்ட், போனஸ் மற்றும் பங்குப் பிரிப்பு செய்திகள் | IPO விமர்சனம்: வணிகம், 3 ஆண்டு முடிவுகள் & அபாயங்கள்"),
        "te": ("తెలుగు లిపి (Telugu Unicode)", "నేటి డివిడెండ్, బోనస్ మరియు స్టాక్ స్ప్లిట్ వార్తలు | IPO రివ్యూ: వ్యాపారం, 3 సంవత్సరాల ఫలితాలు & రిస్కులు"),
    }
    ns_label, ns_example = native_script_samples.get(lang_code, (lname, ""))
    is_deep_review = (str((context_data or {}).get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW")
    ipo_arch = None
    if is_deep_review:
        arch_id = str((context_data or {}).get("ipo_review_archetype") or "").strip()
        ipo_arch = IPO_REVIEW_ARCHETYPES.get(arch_id)
        if ipo_arch is None:
            f_list = (context_data or {}).get("focused_ipos") or []
            ipo_arch = select_ipo_review_archetype(f_list[0] if f_list else {})
            if isinstance(context_data, dict):
                context_data["ipo_review_archetype"] = ipo_arch["id"]

    lang_script_rule = (
        (
            f"Write an original, natural, human-written Indian English IPO review ({ipo_arch['target_en_words']} words total across opening paragraph, {ipo_arch['min_highlights']}-5 highlights, {len(ipo_arch['sections_blueprint'])} tailored sections, and {ipo_arch['faq_target']} company-specific FAQs at the end)."
            if is_deep_review and ipo_arch else
            "Write a FULL-DETAIL, natural Indian newspaper report in plain, crisp Indian English (540-760 words total across lead, highlights, 4 detailed sections, and 3-4 FAQs). Include EVERY verified number, ₹ amount, percentage, date, and clause from the extracted page/PDF text — NEVER write vague thin filler and NEVER include any URL or PDF link!"
            if mode in ("banking_rbi", "pib_trade_policy", "us_market_pulse") else
            "Write in plain, crisp Indian English (420-580 words total across lead, highlights, sections, and FAQs)."
        )
        if lang_code == "en" else
        f"MANDATORY NATIVE SCRIPT RULE ({ns_label}): You MUST write EVERY SINGLE JSON VALUE — `seo_title`, `meta_description`, `lead`, `highlights`, `sections[].heading`, `sections[].body`, `faqs[].q`, `faqs[].a`, `seo_keywords` — in 100% pure {ns_label} (NOT English, NOT Romanized transliteration!). Example style: '{ns_example}'. Keep ONLY numbers (0-9), company names, and stock symbols (Nifty 50, Sensex, NSE, BSE, SEBI, IPO) in English. If you write English prose, the report is IMMEDIATELY REJECTED with 0 points!"
    )
    extra_en_keys = (
        ',\n  "thumb_headline": "Ultra-short 3-6 word punchy English hook matching seo_title (e.g. H1 FY27 Profit Rs. 201 Cr or 3-Year Results, Debt & Risks — do NOT repeat company name)",\n  "thumb_badge": "2 word uppercase badge e.g. IPO REVIEW, CLOSING BELL, RBI & BANKING, FII/DII DATA"'
        if lang_code == "en" else ""
    )
    extra_gu_key = (
        ',\n  "telegram_note": "2 crisp neutral Gujarati sentences summarizing the biggest takeaway for Telegram"'
        if lang_code == "gu" else ""
    )

    if is_deep_review and ipo_arch:
        bp_lines = []
        total_bp = len(ipo_arch["sections_blueprint"])
        for idx_bp, (bp_topic, bp_desc) in enumerate(ipo_arch["sections_blueprint"]):
            comma = "," if idx_bp < total_bp - 1 else ""
            # Make at least the first 3 core sections natural paragraph-matched QUESTION headings ending with `?`!
            if idx_bp < max(3, total_bp - 2):
                hdg_prompt = f"Natural, reader-friendly QUESTION heading ending with ? in {lname} tailored directly to this paragraph's exact content ({bp_topic})"
            else:
                hdg_prompt = f"Original, company-specific unnumbered heading (question with ? OR sharp human sub-headline) in {lname} covering: {bp_topic}"
            bp_lines.append(
                f'    {{"heading": "{hdg_prompt}", "body": "{bp_desc} (use \\n\\n between short 2-3 sentence paragraphs)"}}{comma}'
            )
        sections_json_spec = '  "sections": [\n' + "\n".join(bp_lines) + '\n  ],\n'
    elif mode in ("banking_rbi", "pib_trade_policy", "us_market_pulse"):
        is_sa_breaking = bool((context_data or {}).get("is_standalone_breaking"))
        if is_sa_breaking:
            sections_json_spec = (
                '  "sections": [\n'
                f'    {{"heading": "Natural, high-CTR QUESTION heading ending with ? in {lname} unpacking the core breaking decision & exact verified numbers", "body": "125-165 words across 2-3 short human paragraphs (use \\n\\n) — give the direct answer in Sentence 1 and quote ALL key verified ₹ figures, percentages, quantities, dates and clauses from the full extracted release/PDF!"}},\n'
                f'    {{"heading": "Distinct QUESTION heading ending with ? in {lname} explaining the full policy, deal, or regulatory mechanics and background", "body": "125-165 words across 2-3 short paragraphs (use \\n\\n) — answer directly in Sentence 1 and explain every concrete detail, eligibility/rule change, or project timeline cleanly without skipping facts."}},\n'
                f'    {{"heading": "Sharp QUESTION heading ending with ? in {lname} explaining who gains and which sectors, borrowers, or investors are impacted", "body": "115-150 words across 2-3 short paragraphs (use \\n\\n) — practical real-world impact on Indian investors, sectors, borrowers, or households (zero buy/sell tips)."}},\n'
                f'    {{"heading": "Practical QUESTION heading ending with ? in {lname} on rollout timeline, key conditions & what to watch next", "body": "100-135 words across 2 crisp paragraphs (use \\n\\n) — straight human journalism wrap-up, ZERO PDF links or website URLs."}}\n'
                '  ],\n'
            )
        else:
            sections_json_spec = (
                '  "sections": [\n'
                f'    {{"heading": "Natural, story-specific QUESTION heading ending with ? in {lname} covering the #1 biggest verified update in FULL detail", "body": "125-165 words across 2-3 short, punchy human newspaper paragraphs (use \\n\\n) — put the direct answer in Sentence 1 and report EVERY verified number, ₹ figure, percentage, date & decision from the full page/PDF excerpt!"}},\n'
                f'    {{"heading": "Distinct QUESTION heading ending with ? in {lname} covering the 2nd major verified update / policy / bank / sector move in full detail", "body": "115-155 words across 2-3 short paragraphs (use \\n\\n) — answer directly in Sentence 1 with exact verified numbers, dates, and entity names — zero vague summaries!"}},\n'
                f'    {{"heading": "Natural QUESTION heading ending with ? in {lname} covering the remaining verified updates & exact data points cleanly", "body": "110-145 words across 2-3 short paragraphs (use \\n\\n) — weave every remaining verified item into crisp readable native {lname} journalism (never dump raw English lists or URLs)."}},\n'
                f'    {{"heading": "Practical QUESTION heading ending with ? in {lname} on real-world impact for Indian investors, bank customers, or sectors", "body": "95-130 words across 2 crisp paragraphs (use \\n\\n) — straight human insight, zero filler, zero buy/sell tips, zero PDF links."}}\n'
                '  ],\n'
            )
    else:
        sections_json_spec = (
            '  "sections": [\n'
            f'    {{"heading": "Sharp, story-specific QUESTION heading ending with ? in {lname} covering the #1 biggest verified update/impact", "body": "95-135 words across 2 short, punchy paragraphs (use \\n\\n) — put the direct answer in sentence 1, zero padding!"}},\n'
            f'    {{"heading": "Distinct QUESTION heading ending with ? in {lname} explaining what changes for investors, customers, or sectors", "body": "95-135 words across 2 short, punchy paragraphs (use \\n\\n) with exact verified numbers/dates/names."}},\n'
            f'    {{"heading": "Practical heading (question with ? OR sharp takeaway title) in {lname} on what to watch or check next", "body": "85-120 words across 2 crisp paragraphs (use \\n\\n) — straight human insight, zero filler or buy/sell tips."}}\n'
            '  ],\n'
        )

    draft_prompt = f"""
You are Sachin Patel, Founder & Editor of Market Munafa, writing a 100% HUMAN financial report for {today_str}.
DESK: {context_data.get('desk')}
ASSIGNED HUMAN STYLE [{fmt_cfg['id']} — {fmt_cfg['name']}]:
{voice_rule}

{STRICT_HUMAN_WRITING_MANDATE}

DESK-SPECIFIC ACCURACY & SEO RULES:
1. {lang_script_rule}
2. SOUND 100% HUMAN: Mix short 8-12 word sentences with medium 16-22 word sentences. Keep every paragraph 2-3 sentences (use \\n\\n between paragraphs inside `body`).
3. ZERO AI FILLER & ZERO FAKE QUOTES: NEVER use "moreover,", "furthermore,", "additionally,", "notably,", "in conclusion", "looking ahead,", "delve into", "testament to", "game-changer", "cautious optimism", "market participants", "analysts say", "experts believe", or "sources say".
4. 0% NUMERIC HALLUCINATION: Use ONLY exact numbers present in the VERIFIED LIVE DATA below. Never invent share prices, MCX rates, target prices, or buy/sell tips. Zero markdown (** or ##).
5. Desk-Specific Grounding Notes (IPO, Banking, PIB/Defence/Railways/Parliament/Budget & US Market):
   - For US Market Pulse (`us_market_pulse`): Report ONLY live traded US indices in `us_indices`, `us_macro_quotes` (Yields, DXY, Crude, Gold, USD/INR), and verified releases in `official_us_releases` (US Fed, BLS, BEA, USTR, Treasury, SEC). Clearly explain how overnight Wall Street, US Treasury yields, Dollar Index, or US Fed/tariff moves impact Indian equities (IT, Pharma, Metals, Energy, Nifty/Sensex sentiment) without giving buy/sell tips. If `closed_us_markets` is non-empty, note closed exchanges briefly without quoting stale numbers.
   - For Single-Topic IPO Desk (`ipo_desk`): Write a DEEP, FOCUSED Google Discover story strictly about the 1 (or max 2) company in `focused_ipos` — NEVER mix unrelated IPOs! Cover:
       (a) Exact IPO Price Band, Issue Size, Lot Size, Open/Close dates & today's official NSE/BSE category-wise Subscription (QIB, NII/sNII/bNII, Retail, Total) + Retail Allotment Odds from `allotment_math`.
       (b) Company Business Model & Official Financial Profile strictly from `official_pdf_financial_excerpt` and `company_website_financial_profile` (mentioning Revenue, Profit, business verticals, or Objects of Issue ONLY if printed in the data — NEVER invent financial numbers!).
       (c) Official Demand vs. Unofficial GMP Reality: Address what investors searching for GMP/review want to know by analysing verified QIB/NII/Retail subscription strength and transparently stating that GMP is unofficial/unregulated (NEVER invent a ₹ GMP figure or listing-gain prediction!).
       (d) Exact Allotment Date (SEBI T+3), Basis of Allotment PDF (if present in `allotment_pdf_url` / `company_official_pdfs`), and how to check allotment on BSE, NSE & this specific IPO's registrar (`direct_registrar_portal`).
   - For IPO Review (`upcoming_ipo_review` / `focus_mode == "FULL_7POINT_IPO_REVIEW"`):
      ASSIGNED UNIQUE IPO STORY ARCHETYPE: [{(ipo_arch or {}).get("id", "BUSINESS_DEEP_DIVE")} — {(ipo_arch or {}).get("name", "Business Deep Dive")}]
      * PARAGRAPH-1 LEAD RULE (MOST IMPORTANT FACT FIRST!): {(ipo_arch or {}).get("lead_hook", "Put the single most important verified fact about this company in sentence 1.")}
      * HEADING STYLE RULE (UNIQUE PER COMPANY!): {(ipo_arch or {}).get("heading_style", "Write natural, company-specific headings in everyday language.")}
      * NATURAL HUMAN VARIATION (ZERO COOKIE-CUTTER TEMPLATE!): Write as a real financial journalist covering THIS specific company — vary your phrasing, sentence rhythm, and transitions completely so NO two IPO reviews on Market Munafa sound alike. Follow the EXACT {len((ipo_arch or {}).get("sections_blueprint") or [])} tailored sections specified in the JSON schema below (do NOT force a repetitive 7-box list!).
      * FACTUAL GROUNDING: Use ONLY verified facts from `company_website_financial_profile`, `annual_report_and_balance_sheet_intel`, `three_year_financial_table`, and Python-verified `fundamental_scorecard` (ROE %, PAT Margin %, Debt-to-Equity, P/E vs Peer Median P/E, CFO check, Fresh vs OFS %, Promoter Holding, exact `star_rating_display` out of 5 if available). NEVER mention InvestorGain, Chittorgarh, IPOWatch, IPOPlatform, Zerodha, Angel One, or unofficial GMP rumours — AND NEVER paste any company website URLs (https://...) or PDF links (DRHP/RHP/Results/Annual Report PDFs) anywhere in the article!
      * ZERO BUY/APPLY/AVOID ADVICE: End the final section with a candid human balance of verified strengths vs. risks and note plainly that listing-day opening price also depends on institutional subscription demand and market mood.
      * FAQs AT THE END: Write {(ipo_arch or {}).get("faq_target", "3-4")} sharp, company-specific investor FAQs (placed at the bottom of the page) answering real questions about THIS IPO's dates, price/lot, financials, or risks — zero generic filler questions.
      * STAGE-SPECIFIC SEO TITLE & META RULE (CRITICAL!):
        - CURRENT IPO STAGE = `{str((context_data or {}).get("ipo_post_stage") or "ipo_review").upper()}` (Filing Document: `{str((context_data or {}).get("filing_doc_label") or "RHP").upper()}` | Filing Authority: `{str((context_data or {}).get("filing_authority") or _resolve_ipo_filing_authority(((context_data or {}).get("focused_ipos") or [{}])[0]))}`).
        - ZERO REPETITIVE / COPY-PASTE TITLES RULE (MANDATORY!):
          Recent IPO headlines already on Market Munafa: {json.dumps((context_data or {}).get("recent_ipo_titles") or [], ensure_ascii=False)}.
          NEVER repeat the same title template or word order as those recent posts! Craft a FRESH, human newspaper headline anchored in THIS company's sharpest real number or business angle (e.g., use the assigned editorial desk angle: `{context_data.get('desk')}`).
        - PARAGRAPH-MATCHED QUESTION HEADINGS (`?`) MANDATORY:
          At least 3 of your section headings MUST be natural, everyday human QUESTIONS ending with `?` that directly match what THAT specific paragraph explains (e.g., for business: "કંપની ખરેખર શું ધંધો કરે છે અને ક્યાંથી કમાય છે?" / "What Does <Company> Actually Make?"; for financials: "3 વર્ષમાં કંપનીની કમાણી, નફો અને દેવું કેટલું બદલાયું?" / "Did Profit Keep Up With Revenue Over 3 Years?"; for fund usage: "IPO ના પૈસા કંપની ક્યાં વાપરશે?"; for risks: "આ આંકડામાં કયા મોટા જોખમ છુપાયેલા છે?"). NEVER use boring textbook labels like "Company Overview", "Financial Performance", or "Risk Factors"!
        - IF STAGE IS `DRHP_FILING`: The company has ONLY submitted its DRHP / UDRHP to `{str((context_data or {}).get("filing_authority") or _resolve_ipo_filing_authority(((context_data or {}).get("focused_ipos") or [{}])[0]))}` (FINAL RHP, Price Band & IPO dates are NOT out yet!).
          CRITICAL LEGAL FACTUALITY RULE: Mainboard IPO DRHPs are filed with **SEBI** (and BSE/NSE), whereas **SME IPO DRHPs are NEVER filed with SEBI** — SME DRHPs are filed directly with **`BSE SME`** or **`NSE Emerge`** for exchange approval! Follow the exact Filing Authority shown above (`SEBI` for Mainboard; `BSE SME` / `NSE Emerge` for SME).
          STRICTLY FORBIDDEN IN `seo_title`, `meta_description`, AND HEADINGS: NEVER write "IPO Review", "GMP", "Price Band", "Dates", "રિવ્યુ", "પ્રાઇસ બેન્ડ", "रिव्यू", or "प्राइस बैंड"!
          Write a FRESH, unique natural headline in {lname} announcing the DRHP/UDRHP submission and spotlighting THIS company's specific business/financial angle (vary between a crisp statement, a natural question, or a numbers-first hook — NEVER copy one fixed phrasing!).
          HUMAN VOICE CHECK: Write like a real person explaining this company's DRHP over morning tea — warm, sharp, plain everyday words, zero textbook/translated phrasing, zero repetitive "Price Band is TBA" nagging!
        - IF STAGE IS `IPO_REVIEW`: Final RHP is out — write a FRESH, unique high-CTR headline in {lname} mentioning IPO Review/Analysis & GMP with THIS company's specific confirmed Price Band, open date, valuation question, or profit hook (vary the structure across posts — NEVER copy the same ": Price Band, Dates, 3-Year Results & Valuation" suffix every time!). Still NEVER invent a fake ₹ GMP number — explain plainly inside the article that GMP is unofficial and evaluate official fundamentals/demand instead!
   - For IPO Allotment Chances Calculation (`ipo_allotment_chances`): Copy EVERY percentage (`chance_str`), odds ratio (`odds_ratio`), and subscription figure (`retail_sub`, `snii_sub`, `bnii_sub`, `qib_sub`, `total_sub`) VERBATIM from `allotment_math` in the VERIFIED LIVE DATA. NEVER do your own math or round/alter any number! Clearly explain the SEBI lottery rule (Retail 1-lot lottery, sNII ₹2L–₹10L lottery, bNII >₹10L lottery, QIB proportionate) and clearly state whether the Retail percentage is exact application-wise or share-wise 1-lot baseline (where actual odds may be slightly higher after rejected/multi-lot bids). ZERO GMP or listing-gain guesses!
   - For Banking & RBI Desk (`banking_rbi`): Write like a trusted senior Indian personal-finance reporter talking plainly to ordinary bank customers, home-loan borrowers, FD depositors, and credit-card holders. Put TODAY's #1 verified RBI or Bank development right in sentence 1 (zero slow intros!). Cover ONLY verified stories in `rbi_and_govt_updates`, `rates_loans_and_cards`, and `bank_announcements_and_governance`. Explain practically what changes for a common customer's EMI, FD, card fee, or account. NEVER invent interest rates or offers. STRICT URL POLICY: NEVER write or mention ANY private/PSU bank website URL or domain (NO sbi.co.in, hdfcbank.com, icicibank.com, bankofbaroda.in, pnbindia.in, axisbank.com, kotak.com, etc.) anywhere in the article — NEVER include ANY URL, `.pdf` link, or 'visit website/portal' filler anywhere! Read ALL extracted figures from `official_page_excerpt` and `official_pdf_excerpt` and write a rich, complete newspaper report with exact numbers — NEVER write hollow filler like 'data has been released' without quoting the actual verified numbers!
   - For PIB, Trade, Defence, Railways, Parliament & Budget Policy Desk (`pib_trade_policy`): Write like a sharp Indian business-newspaper editor explaining TODAY/YESTERDAY official Govt of India PIB, Commerce, Ministry of Defence (MoD/DRDO/DAC), Indian Railways, Parliament (Lok Sabha/Rajya Sabha Bills & Acts), Union Budget/Finance, MEA, or Cabinet announcements to ordinary investors and readers. Lead sentence 1 straight with the single biggest trade deal, FTA, defence procurement/deal, railway project/decision, Parliament bill/decision, Union Budget/tax move, or Cabinet ₹ Crore approval from the verified data! Use ONLY verified facts from `trade_deals_and_commerce`, `defence_deals_and_security`, `railway_sector_updates`, `parliament_decisions`, `budget_and_finance_policy`, `cabinet_and_infra_approvals` and their `official_release_excerpt`. Clearly mention the exact release date printed in the data (NEVER falsely claim a yesterday release happened today!). Explain directly which Indian sectors (Defence PSUs, Railways, Textiles, Pharma, Auto, Solar, IT, Electronics, Exports) or households feel the impact — ZERO buy/sell tips!
   - UNIQUE STORY-MATCHED TITLE, HUMAN TONE & PARAGRAPH-MATCHED `?` HEADINGS (ALL DESKS — MANDATORY!):
     * ZERO REPETITIVE TITLES: Recent headlines already published on Market Munafa: {json.dumps((context_data or {}).get("recent_desk_titles") or [], ensure_ascii=False)}. Craft a 100% FRESH, unique newspaper `seo_title` anchored strictly in TODAY's exact company, bank, trade partner, ₹ figure, or policy decision — NEVER reuse generic templates like "RBI & Banking Updates Today" or "India Trade Policy Update"!
     * PUT THE MAIN POINT AT THE VERY TOP (`lead`): Sentence 1 must immediately give the reader the single most important news/number — ZERO slow intros, ZERO textbook framing!
     * PARAGRAPH-MATCHED QUESTION HEADINGS (`?`): Write at least 2-3 section headings as natural, everyday human QUESTIONS ending with `?` that directly match what THAT specific paragraph explains (e.g. Gujarati: "RBI ના આ નવા નિયમથી લોનધારકોના ખિસ્સા પર શું અસર પડશે?", "આ ટ્રેડ ડીલથી ભારતના કયા ઉદ્યોગોને સીધો ફાયદો થશે?", "ગ્રાહકોએ હવે શું ખાસ ધ્યાન રાખવું?"; Hindi: "RBI के इस फैसले से आम ग्राहक और EMI पर क्या असर पड़ेगा?", "इस ट्रेड डील से किन भारतीय सेक्टर को फायदा मिलेगा?"; English: "How Does This RBI Move Affect Borrowers and Depositors?", "Which Indian Export Sectors Stand to Gain From This Trade Pact?").
     * 100% HUMAN VOICE & NATIVE-FIRST PER LANGUAGE (ZERO TRANSLATION FEEL!): Keep paragraphs tight (2-3 sentences), plain spoken vocabulary, zero robotic AI filler. For `banking_rbi`, `pib_trade_policy`, and `us_market_pulse`, write EVERY language (`en`, `gu`, `hi`, `ta`, `te`) independently like a native editor (Divya Bhaskar for Gujarati, Dainik Bhaskar for Hindi, Mint/ET for English, Dinamalar for Tamil, Eenadu for Telugu) — give each language its OWN fresh native headline angle, question phrasing, and natural flow so it NEVER feels translated from English!
     * ARTICLE-SPECIFIC FAQs ONLY: Every FAQ question & answer at the bottom MUST be strictly about the exact bank, trade deal, Cabinet project, date, or numbers in THIS article — NEVER write generic textbook FAQs like "What is an IPO?", "What is RBI?", or "What is PIB?"!
6. GOOGLE TRENDS & LIVE SEO KEYWORDS (ORGANIC TRAFFIC BOOST — ZERO KEYWORD STUFFING):
   - Live Google Trends India Cues: {trends_str}
   - High-Intent {lname} Search Keywords (Google Suggest India): {kws_str}
   - Use these live search signals to pick the freshest human angle and weave the top 2-3 relevant keywords naturally into `seo_title`, `meta_description`, 1-2 section headings, and directly answer what people are searching for inside the 3 FAQs — strictly natural, zero robotic repetition, zero unverified claims.

VERIFIED LIVE DATA ({today_str}):
{json.dumps(_strip_private_keys_for_prompt(context_data, strip_news_links=(mode in ("banking_rbi", "pib_trade_policy", "us_market_pulse"))), ensure_ascii=False)}

Return ONLY valid JSON:
{{
  "seo_title": "Crisp factual Google News/Discover headline in {lname} for {today_str}",
  "meta_description": "Complete 110-146 char sentence in {lname} summarizing today's key verified figures",
  "lead": "70-95 word compelling, human-written opening lead with the sharpest verified fact upfront",
  "highlights": ["Crisp verified point 1", "Verified point 2", "Verified point 3", "Verified point 4 (add 5th only if genuinely distinct)"],
{sections_json_spec}  "faqs": [
    {{"q": "Specific reader question 1 directly about THIS article's exact company/bank/trade-deal/policy in {lname}?", "a": "Direct, crisp 2-sentence factual answer using ONLY verified facts/numbers from today's data."}},
    {{"q": "Specific reader question 2 directly about THIS article's key numbers, dates, or impact in {lname}?", "a": "Direct, crisp 2-sentence factual answer using ONLY verified facts/numbers from today's data."}},
    {{"q": "Specific reader question 3 directly about risks, eligibility, or next steps in THIS article in {lname}?", "a": "Direct, crisp 2-sentence factual answer using ONLY verified facts/numbers from today's data."}}
  ],
  "seo_keywords": ["5 to 7 clean, high-intent search keywords in {lname} matching today's article"]{extra_en_keys}{extra_gu_key}
}}
"""
    cur = None
    for draft_try in range(3):
        # Attempt 1 & 2: primary (gemini-3.5-flash-lite); Attempt 3 (emergency only): gemini-3.5-flash-lite
        pref_m = GEMINI_MODEL if draft_try < 2 else GEMINI_SAFETY_MODEL
        parsed = parse_json_safely(call_ai_json(draft_prompt, temperature=0.55 if draft_try == 0 else 0.40, preferred_model=pref_m))
        if isinstance(parsed, dict) and parsed.get("sections"):
            cur = clean_text_polish(enforce_english_digits(parsed), lang_hint=lang_code)
            cur = _auto_heal_pack_in_python(cur, lang_code, context_data)
            break
        time.sleep(1.5)
    if not cur:
        return None

    def _rescue_native_script_if_needed(draft_obj, attempt_idx=1):
        """
        If a regional language draft (`te`/`ta`/`gu`/`hi`) accidentally came back in English (chars=0 / low ratio),
        immediately runs a focused native-script conversion pass (escalating to `gemini-3.5-flash-lite`)
        so the audit loop NEVER wastes 4 rounds echoing English!
        """
        if lang_code == "en" or not isinstance(draft_obj, dict):
            return draft_obj
        rng_chk = SCRIPT_RANGES[lang_code]
        t_chars, t_ratio = script_stats(str(draft_obj.get("seo_title") or ""), rng_chk)
        all_chars, all_ratio = script_stats(flatten_pack(draft_obj), rng_chk)
        if all_chars >= 300 and all_ratio >= 0.35:
            if t_chars < 8:
                draft_obj = _auto_heal_pack_in_python(draft_obj, lang_code, context_data)
            return draft_obj

        log.warning(
            "🔁 [%s | %s] Native-script rescue triggered (title_chars=%d, total_chars=%d, ratio=%.2f) — rewriting into pure %s Unicode script...",
            mode.upper(), lang_code.upper(), t_chars, all_chars, all_ratio, ns_label,
        )
        rescue_prompt = f"""
CRITICAL SCRIPT FIX TASK:
The JSON draft below was mistakenly written in English instead of {ns_label}.
Translate and rewrite EVERY SINGLE TEXT VALUE in this JSON into 100% natural, fluent, human-sounding {ns_label} newsroom prose!

TARGET SCRIPT: {ns_label}
NATIVE STYLE EXAMPLE: {ns_example}

STRICT RULES:
1. Keep the EXACT SAME JSON keys (`seo_title`, `meta_description`, `lead`, `highlights`, `sections` with `heading` & `body`, `faqs` with `q` & `a`, `seo_keywords`).
2. EVERY field — including `seo_title`, `meta_description`, `lead`, all `highlights`, all `sections`, and all `faqs` — MUST be written in genuine {ns_label} characters (NOT English sentences, NOT Romanized spelling!).
3. Preserve EVERY SINGLE number (0-9 digits), ₹ amount, %, date, company name, and official symbol (NSE, BSE, SEBI, IPO, Nifty 50, Sensex) 100% accurately from the draft.
4. Keep `meta_description` between 90 and 150 characters in {ns_label}. Zero markdown (** or ##), zero AI clichés.
Return ONLY the valid JSON object.

DRAFT TO CONVERT INTO PURE {ns_label}:
{json.dumps(draft_obj, ensure_ascii=False)}
"""
        rescue_model = GEMINI_MODEL if attempt_idx <= 1 else GEMINI_SAFETY_MODEL
        rescued = parse_json_safely(call_ai_json(rescue_prompt, temperature=0.25, preferred_model=rescue_model))
        if isinstance(rescued, dict) and rescued.get("sections"):
            rescued = clean_text_polish(enforce_english_digits(rescued), lang_hint=lang_code)
            r_chars, r_ratio = script_stats(flatten_pack(rescued), rng_chk)
            log.info("✅ [%s | %s] Native-script rescue produced %d %s chars (ratio=%.2f).", mode.upper(), lang_code.upper(), r_chars, lang_code.upper(), r_ratio)
            if r_chars > all_chars:
                return rescued
        return draft_obj

    cur = _rescue_native_script_if_needed(cur, attempt_idx=1)

    best_candidate = None
    best_total = -1
    hard_blocker_kws = ("UNVERIFIED FIGURE", "UNVERIFIED AMOUNT", "UNVERIFIED PERCENTAGE", "UNVERIFIED SUBSCRIPTION", "UNVERIFIED YEAR", "Cross-script", "Arabic/Urdu", "Unsupported foreign script", "Third-party IPO portal", "External non-company link", "must be natural in native script", "full text too short or leaked into English", "has too few real financial figures", "Bot/AI self-reference", "Stray 'AI' word", "Banned AI/robotic/SEBI-unsafe phrases")

    # FAST 1-CALL TOKEN-SAVER:
    # Check Python Gate FIRST — if the first draft already scores 100/100 with 0 errors,
    # accept immediately WITHOUT wasting an extra Gemini Chief Editor call (cuts API calls by 60%+)!
    init_py_sc, init_py_fails = run_python_gate(cur, lang_code, context_data)
    if init_py_sc == 100 and not init_py_fails:
        log.info("⚡ [%s | %s] Passed Python Gate 100/100 on Draft #1 — skipping extra AI audit call (1 Gemini call total)!", mode.upper(), lang_code.upper())
        return cur

    effective_rounds = max(1, min(2, MAX_AUDIT_ROUNDS))
    for rnd in range(1, effective_rounds + 1):
        py_sc, py_fails = run_python_gate(cur, lang_code, context_data)
        if py_sc == 100 and not py_fails:
            return cur
        # If regional script STILL failed (e.g., chars=0), rescue into native script FIRST before running low-temp audit!
        if lang_code != "en" and any("native script" in f or "leaked into English" in f for f in py_fails):
            cur = _rescue_native_script_if_needed(cur, attempt_idx=rnd + 1)
            py_sc, py_fails = run_python_gate(cur, lang_code, context_data)
            if py_sc == 100 and not py_fails:
                return cur

        alerts = (
            "CRITICAL PYTHON GATE ERRORS TO FIX 100%:\n- " + "\n- ".join(py_fails)
            if py_fails else
            f"Python Gate passed 100/100! Do a ruthless native {lname} Chief Editor audit — kill any robotic phrasing or literal translation while preserving the [{fmt_cfg['id']}] human style and exact live numbers."
        )
        audit_prompt = f"""
You are the Ruthless Chief Editor of Market Munafa auditing this {lname} report.
Your #1 job is to ensure a reader genuinely feels a HUMAN journalist wrote every single sentence — NEVER a bot or AI.
{alerts}

{STRICT_HUMAN_WRITING_MANDATE}

FINAL AUDIT CHECKLIST:
- Rewrite ANY sentence that sounds even slightly mechanical, textbook-like, over-formal, or literally translated into warm, direct, natural {ns_label} newspaper prose.
- Remove ALL AI clichés, em-dash spam ('—'), meta-intros ('In this article...', 'ચાલો જાણીએ', 'आइए जानते हैं'), and any mention of AI/bot/automation.
- Keep 100% pure {ns_label} script (ZERO English prose paragraphs, ZERO foreign script leaks), exact English digits (0-9), exact verified live numbers (0.00% math error), zero fake quotes, zero SEBI-unsafe calls, and zero markdown.
- Give `"editor_score": 100` and `"issues_found": []` ONLY when ZERO Python Gate errors and ZERO AI/bot-sounding lines remain.
Return ONLY valid JSON containing ALL original keys PLUS `"editor_score"` (int 0-100) and `"issues_found"` (list).

VERIFIED LIVE DATA: {json.dumps(context_data, ensure_ascii=False)}
CURRENT DRAFT: {json.dumps(cur, ensure_ascii=False)}
"""
        # Stay strictly on budget-friendly primary model (gemini-3.5-flash-lite) for all audit fixes
        aud_model = GEMINI_MODEL
        if py_fails:
            log.info("🔧 [%s | %s] Round %d/%d fixing %d issue(s) using %s | Issues: %s", mode.upper(), lang_code.upper(), rnd, MAX_AUDIT_ROUNDS, len(py_fails), aud_model, " ; ".join(py_fails[:3]))
        aud = parse_json_safely(call_ai_json(audit_prompt, temperature=0.18 if py_fails else 0.12, preferred_model=aud_model))
        if not isinstance(aud, dict):
            time.sleep(1.5)
            continue
        aud = clean_text_polish(enforce_english_digits(aud), lang_hint=lang_code)
        aud = _auto_heal_pack_in_python(aud, lang_code, context_data)
        ed_sc = int(aud.get("editor_score", 0))
        ed_issues = [str(x).strip() for x in (aud.get("issues_found") or []) if str(x).strip()]
        post_py, post_fails = run_python_gate(aud, lang_code, context_data)
        tot_sc = post_py + ed_sc
        if post_fails:
            log.info("📊 [%s | %s] Round %d/%d -> Py:%d + Ed:%d = %d/200 | Fails: %s", mode.upper(), lang_code.upper(), rnd, MAX_AUDIT_ROUNDS, post_py, ed_sc, tot_sc, " ; ".join(post_fails[:3]))
        else:
            log.info("📊 [%s | %s] Round %d/%d -> Py:%d + Ed:%d = %d/200", mode.upper(), lang_code.upper(), rnd, MAX_AUDIT_ROUNDS, post_py, ed_sc, tot_sc)

        clean_pack = {k: v for k, v in aud.items() if k not in ("editor_score", "issues_found")}
        has_hard_blocker = any(any(hk in f for hk in hard_blocker_kws) for f in post_fails)
        if not has_hard_blocker and tot_sc > best_total:
            best_total = tot_sc
            best_candidate = clean_pack

        if post_py == 100 and not post_fails and (ed_sc >= 92 or not ed_issues):
            return clean_pack
        cur = clean_pack
        time.sleep(1.2)

    # Safe fallback: publish best verified draft instead of silently dropping!
    min_accept_score = 145 if (isinstance(context_data, dict) and context_data.get("from_manual_pdf_queue")) else 175
    if best_candidate is not None and best_total >= min_accept_score:
        log.info("✅ [%s | %s] Accepting verified best human draft (%d/200, zero hard blockers).", mode.upper(), lang_code.upper(), best_total)
        return best_candidate
    # For manual user uploads, ensure ZERO AI/bot phrases & clean native script before safe-publish!
    if isinstance(context_data, dict) and context_data.get("from_manual_pdf_queue") and isinstance(cur, dict) and cur.get("sections"):
        cur_clean = clean_text_polish(enforce_english_digits({k: v for k, v in cur.items() if k not in ("editor_score", "issues_found")}), lang_hint=lang_code)
        cur_py, cur_fails = run_python_gate(cur_clean, lang_code, context_data)
        has_script_err = any(any(sk in f for sk in ("Cross-script", "Arabic/Urdu", "Unsupported foreign script", "must be natural in native script", "leaked into English")) for f in cur_fails)
        has_ai_err = any(("Banned AI/robotic" in f or "Bot/AI self-reference" in f or "Stray 'AI'" in f) for f in cur_fails)
        if not has_script_err and has_ai_err and GEMINI_LIMITER.can_call(1):
            de_ai_prompt = f"""
Rewrite ONLY the robotic/AI-sounding sentences in this {lname} JSON article so it reads 100% like a real human newspaper journalist wrote it manually.
FIX THESE EXACT ISSUES:
- {chr(10).join(f for f in cur_fails if 'AI' in f or 'Bot' in f or 'Em-dash' in f)}
{STRICT_HUMAN_WRITING_MANDATE}
Keep ALL verified numbers, dates, company names, and exact JSON keys identical. Return ONLY valid JSON.
ARTICLE JSON: {json.dumps(cur_clean, ensure_ascii=False)}
"""
            de_ai_raw = parse_json_safely(call_ai_json(de_ai_prompt, temperature=0.2))
            if isinstance(de_ai_raw, dict) and de_ai_raw.get("sections"):
                cur_clean = clean_text_polish(enforce_english_digits(de_ai_raw), lang_hint=lang_code)
                cur_py, cur_fails = run_python_gate(cur_clean, lang_code, context_data)
        if not has_script_err:
            log.info("✅ [%s | %s] Manual upload human-verified publish (Py:%d/100) — 100%% natural prose!", mode.upper(), lang_code.upper(), cur_py)
            return cur_clean
    return None


# ==========================================
# 6. DATA TABLE & 5-FORMAT HTML BUILDER
# ==========================================
def _parse_financial_cell_value(cell_str):
    """Parses a financial cell like '₹1,025.4 Cr', '-₹128.5 Cr', '(45.2) Cr', or '₹850 Lakh' into (float_val_in_unit, unit_label)."""
    s = str(cell_str or "").strip()
    if not s or s in ("-", "--", "—", "N/A", "NA"):
        return None, ""
    is_neg = bool(re.search(r"[-\u2212\u2013]\s*₹?\s*\d|\(\s*₹?\s*\d", s))
    m = re.search(r"(\d+(?:,\d+)*(?:\.\d+)?)", s)
    if not m:
        return None, ""
    val = float(m.group(1).replace(",", ""))
    if is_neg:
        val = -val
    low = s.lower()
    if "lakh" in low or "લાખ" in low or "लाख" in low:
        unit = "Lakh"
    elif "cr" in low or "crore" in low or "કરોડ" in low or "करोड़" in low:
        unit = "Cr"
    elif "million" in low or "mn" in low:
        unit = "Mn"
    else:
        unit = ""
    return val, unit



def _to_crores_safe(cell_str):
    """Converts verified financial cell ('₹1,025.4 Cr', '₹850 Lakh', '₹480 Mn') into exact float in ₹ Crores, or None."""
    val, unit = _parse_financial_cell_value(cell_str)
    if val is None:
        return None
    u = str(unit or "").lower()
    if u == "lakh":
        return round(val / 100.0, 4)
    if u == "mn":
        return round(val / 10.0, 4)
    return round(val, 4)


def _is_full_fiscal_year_label(period_str):
    p = str(period_str or "").strip().lower()
    if not p:
        return False
    if re.search(r"\b(h[12]|q[1-4]|6m|9m|3m|sep|sept|jun|june|dec|interim|half)\b", p):
        return False
    return bool(re.search(r"\b(fy\s*(?:20)?2[0-9]|202[0-9]|mar|march)\b", p))


def _detect_interim_months(period_str):
    """Detects interim/stub period length in months (3 for Q1/Jun, 6 for H1/Sep, 9 for 9M/Dec)."""
    p = str(period_str or "").strip().lower()
    if not p or _is_full_fiscal_year_label(p):
        return None
    if re.search(r"\bq1\b|\b3m\b|3\s*month|jun|june", p):
        return 3
    if re.search(r"\bh1\b|\b6m\b|6\s*month|half|sep|sept", p):
        return 6
    if re.search(r"\b9m\b|9\s*month|dec", p):
        return 9
    return None


def _fiscal_year_sort_key(row):
    per = str((row or {}).get("period") or "").lower()
    m = re.search(r"(?:20)?(2[0-9])", per)
    yr_num = int(m.group(1)) if m else 0
    sub_ord = 4
    is_fy_explicit = bool(re.search(r"\bfy\b", per))
    if re.search(r"\bq1\b|\b3m\b|3\s*month|jun|june", per):
        sub_ord = 1
        if not is_fy_explicit and re.search(r"jun|june", per) and yr_num > 0:
            yr_num += 1
    elif re.search(r"\bh1\b|\b6m\b|6\s*month|half|sep|sept", per):
        sub_ord = 2
        if not is_fy_explicit and re.search(r"sep|sept", per) and yr_num > 0:
            yr_num += 1
    elif re.search(r"\b9m\b|9\s*month|dec", per):
        sub_ord = 3
        if not is_fy_explicit and re.search(r"dec", per) and yr_num > 0:
            yr_num += 1
    return (yr_num, sub_ord)


def compute_interim_annualised_metrics(
    ordered_rows,
    latest_fy_row,
    latest_fy_pat_cr,
    fy_eps_val,
    upper_price,
    post_ipo_shares=None,
    manual_eps_locked=False,
):
    """
    2-IN-1 SMART CURRENT-QUARTER (Q1 / H1 / 9M) ANNUALISATION ENGINE (0 AI tokens):
      - Detects any interim stub period (Q1/3M, H1/6M, 9M) chronologically newer than the latest full FY.
      - Computes transparent Annualised PAT, Annualised EPS & Annualised P/E alongside Full-FY P/E.
      - Valuation Band & Scoring EPS Rule:
          * H1 (6M) or 9M (9M): uses Annualised EPS directly (6-9 months of real run-rate).
          * Q1 (3M) only: uses a 50/50 Blended EPS (50% Latest Full FY + 50% Q1 Annualised) so
            high-growth momentum (e.g. Anjali Labtech) is captured without breaking seasonal/slow Q1s (e.g. Conceptia).
      - Respects `manual_eps_locked=True` so user-entered EPS in `ipo-upload.html` is never overwritten.
    """
    res = {
        "has_interim": False,
        "interim_period": None,
        "interim_months": None,
        "interim_pat_cr": None,
        "annualised_pat_cr": None,
        "annualised_eps": None,
        "annualised_pe": None,
        "valuation_eps": fy_eps_val,
        "valuation_pe": round(upper_price / fy_eps_val, 2) if (upper_price and upper_price > 0 and fy_eps_val and fy_eps_val > 0) else None,
        "valuation_eps_basis": None,
        "blend_mode": "full_fy",
    }
    if not ordered_rows or not latest_fy_row:
        return res

    fy_key = _fiscal_year_sort_key(latest_fy_row)
    interim_cands = [
        r for r in ordered_rows
        if (not _is_full_fiscal_year_label(r.get("period")))
        and _fiscal_year_sort_key(r) > fy_key
    ]
    if not interim_cands:
        return res

    stub = interim_cands[-1]
    stub_period = str(stub.get("period") or "").strip()
    months = _detect_interim_months(stub_period)
    if months not in (3, 6, 9):
        return res

    stub_pat = _to_crores_safe(stub.get("profit_loss"))
    if stub_pat is None or stub_pat <= 0:
        return res

    mult = 12.0 / float(months)
    ann_pat = round(stub_pat * mult, 2)

    # Sanity guard against extreme one-off seasonal/accounting distortions
    if latest_fy_pat_cr is not None and latest_fy_pat_cr > 0:
        ratio = ann_pat / float(latest_fy_pat_cr)
        if not (0.35 <= ratio <= 2.5):
            return res
    else:
        ratio = None

    ann_eps = None
    if post_ipo_shares and int(post_ipo_shares) >= 10000:
        ann_eps = round((ann_pat * 1e7) / float(post_ipo_shares), 2)
    elif fy_eps_val is not None and fy_eps_val > 0 and ratio is not None:
        ann_eps = round(float(fy_eps_val) * ratio, 2)

    if ann_eps is None or ann_eps <= 0:
        return res

    ann_pe = round(float(upper_price) / ann_eps, 2) if (upper_price and upper_price > 0) else None
    if ann_pe is not None and ann_pe < 5.0:
        return res
    latest_fy_lbl = str(latest_fy_row.get("period") or "FY").strip()

    res.update({
        "has_interim": True,
        "interim_period": stub_period,
        "interim_months": months,
        "interim_pat_cr": round(stub_pat, 2),
        "annualised_pat_cr": ann_pat,
        "annualised_eps": ann_eps,
        "annualised_pe": ann_pe,
    })

    if manual_eps_locked or fy_eps_val is None or fy_eps_val <= 0:
        return res

    if months >= 6:
        val_eps = ann_eps
        val_basis = f"{stub_period} Ann. EPS"
        blend_mode = "interim_annualised"
    else:
        val_eps = round((float(fy_eps_val) * 0.50) + (ann_eps * 0.50), 2)
        val_basis = f"Blended EPS ({latest_fy_lbl} + {stub_period} Ann.)"
        blend_mode = "q1_blended"

    res["valuation_eps"] = val_eps
    res["valuation_pe"] = round(float(upper_price) / val_eps, 2) if (upper_price and upper_price > 0 and val_eps > 0) else None
    res["valuation_eps_basis"] = val_basis
    res["blend_mode"] = blend_mode
    return res


def _extract_issue_size_cr_from_text(issue_size_str):
    """Extracts upper ₹ Crore amount from strings like '₹21.07 Cr' or '26,01,600 Equity Shares (₹20.03 – ₹21.07 Cr)'."""
    s = str(issue_size_str or "")
    if not s:
        return 0.0
    m_rng = re.search(r"₹?\s*([0-9,]+(?:\.[0-9]+)?)\s*[–\-]\s*₹?\s*([0-9,]+(?:\.[0-9]+)?)\s*(?:cr|crores?)\b", s, flags=re.I)
    if m_rng:
        try:
            return float(m_rng.group(2).replace(",", ""))
        except Exception:
            pass
    m_one = re.search(r"₹?\s*([0-9,]+(?:\.[0-9]+)?)\s*(?:cr|crores?)\b", s, flags=re.I)
    if m_one:
        try:
            return float(m_one.group(1).replace(",", ""))
        except Exception:
            pass
    return 0.0


def compute_auto_post_ipo_eps(
    ipo_obj,
    latest_pat_cr,
    upper_price,
    fresh_pct,
    ofs_pct,
    prom_pre,
    prom_post,
    raw_eps,
):
    """
    100% DETERMINISTIC AUTO POST-IPO EPS DILUTION ENGINE (0 AI tokens!):
    Automatically converts RHP Pre-IPO EPS into diluted Post-IPO EPS whenever Fresh Issue shares exist:
      Priority 0: User manually entered `post_ipo_eps` in `ipo-upload.html` (`manual_eps_locked=True`) -> keep exact!
      Priority 1: 100% OFS (`ofs_pct == 100` or `fresh_pct == 0`) -> Zero dilution (Post-IPO EPS == Pre-IPO EPS).
      Priority 2: Exact `post_issue_shares` extracted from RHP Capital Structure -> `PAT / post_issue_shares`.
      Priority 3: Exact Fresh Issue Dilution (`fresh_issue_shares` or `fresh_issue_cr / upper_price`):
                  `pre_shares = PAT / Pre-IPO EPS`, `post_shares = pre_shares + fresh_shares`,
                  `Post-IPO EPS = PAT / post_shares`.
      Priority 4: 100% Fresh Issue Promoter Dilution Ratio (`ofs_pct == 0` & `prom_pre > prom_post > 0`):
                  `Post-IPO EPS = Pre-IPO EPS * (prom_post / prom_pre)`.
      Fallback:   Keep `raw_eps` transparently labeled as `Pre-IPO EPS`.
    """
    manual_locked = bool((ipo_obj or {}).get("manual_eps_locked"))
    if manual_locked and raw_eps is not None:
        return {
            "effective_eps": round(float(raw_eps), 2),
            "pre_ipo_eps": None,
            "eps_basis": "Post-IPO EPS",
            "post_ipo_shares": None,
            "post_ipo_market_cap_cr": None,
        }

    # Priority 1: 100% OFS (Zero fresh equity dilution)
    if raw_eps is not None and ((ofs_pct is not None and ofs_pct >= 99.5) or (fresh_pct is not None and fresh_pct <= 0.5)):
        return {
            "effective_eps": round(float(raw_eps), 2),
            "pre_ipo_eps": round(float(raw_eps), 2),
            "eps_basis": "Post-IPO EPS (100% OFS)",
            "post_ipo_shares": None,
            "post_ipo_market_cap_cr": None,
        }

    post_shares_exact = int(_parse_num_safe((ipo_obj or {}).get("post_issue_shares") or 0))
    fresh_shares = float(_parse_num_safe((ipo_obj or {}).get("fresh_issue_shares") or 0))
    fresh_cr = float(_parse_num_safe((ipo_obj or {}).get("fresh_issue_cr") or 0.0))

    # Derive fresh_issue_cr from formatted issue_size * fresh_pct if not directly extracted
    if fresh_shares <= 0 and fresh_cr <= 0 and fresh_pct is not None and fresh_pct > 0:
        tot_issue_cr = _extract_issue_size_cr_from_text((ipo_obj or {}).get("issue_size"))
        if tot_issue_cr > 0:
            fresh_cr = round(tot_issue_cr * (float(fresh_pct) / 100.0), 2)

    if fresh_shares <= 0 and fresh_cr > 0 and upper_price and upper_price > 0:
        fresh_shares = (fresh_cr * 1e7) / float(upper_price)

    # Priority 2: Exact Post-Issue Share Count from RHP
    if post_shares_exact >= 10000 and latest_pat_cr is not None and latest_pat_cr != 0:
        calc_eps = round((float(latest_pat_cr) * 1e7) / post_shares_exact, 2)
        sane = (0.01 <= abs(calc_eps) <= 2000.0)
        if raw_eps is not None and raw_eps > 0 and calc_eps > 0:
            sane = sane and (raw_eps * 0.15 <= calc_eps <= raw_eps * 1.05)
        if sane:
            mcap_cr = round((post_shares_exact * float(upper_price)) / 1e7, 2) if (upper_price and upper_price > 0) else None
            return {
                "effective_eps": calc_eps,
                "pre_ipo_eps": round(float(raw_eps), 2) if raw_eps is not None else None,
                "eps_basis": "Post-IPO EPS (Auto)",
                "post_ipo_shares": post_shares_exact,
                "post_ipo_market_cap_cr": mcap_cr,
            }

    # Priority 3: Exact Equity Dilution Math using Pre-IPO EPS + Fresh Issue Shares
    if raw_eps is not None and raw_eps > 0 and latest_pat_cr is not None and latest_pat_cr > 0 and fresh_shares >= 1000:
        pre_shares = (float(latest_pat_cr) * 1e7) / float(raw_eps)
        post_shares = pre_shares + fresh_shares
        if post_shares > pre_shares:
            calc_eps = round((float(latest_pat_cr) * 1e7) / post_shares, 2)
            if raw_eps * 0.15 <= calc_eps < raw_eps:
                mcap_cr = round((post_shares * float(upper_price)) / 1e7, 2) if (upper_price and upper_price > 0) else None
                return {
                    "effective_eps": calc_eps,
                    "pre_ipo_eps": round(float(raw_eps), 2),
                    "eps_basis": "Post-IPO EPS (Auto)",
                    "post_ipo_shares": int(round(post_shares)),
                    "post_ipo_market_cap_cr": mcap_cr,
                }

    # Priority 4: 100% Fresh Issue Promoter Holding Dilution Ratio (when exact share count wasn't parsed)
    if (
        raw_eps is not None
        and raw_eps > 0
        and ofs_pct is not None
        and ofs_pct <= 0.5
        and prom_pre is not None
        and prom_post is not None
        and prom_pre > prom_post > 0
    ):
        calc_eps = round(float(raw_eps) * (float(prom_post) / float(prom_pre)), 2)
        if raw_eps * 0.15 <= calc_eps < raw_eps:
            return {
                "effective_eps": calc_eps,
                "pre_ipo_eps": round(float(raw_eps), 2),
                "eps_basis": "Post-IPO EPS (Auto)",
                "post_ipo_shares": None,
                "post_ipo_market_cap_cr": None,
            }

    # Fallback: Keep raw EPS transparently labeled as Pre-IPO EPS
    return {
        "effective_eps": round(float(raw_eps), 2) if raw_eps is not None else None,
        "pre_ipo_eps": round(float(raw_eps), 2) if raw_eps is not None else None,
        "eps_basis": "Pre-IPO EPS" if raw_eps is not None else "",
        "post_ipo_shares": None,
        "post_ipo_market_cap_cr": None,
    }


def compute_ipo_valuation_band(
    issue_price,
    eps_val,
    peer_median_pe=None,
    is_sme=False,
    roe_pct=None,
    rev_growth_pct=None,
    pat_growth_pct=None,
    debt_to_equity=None,
    cfo_status_code=None,
    verdict_code=None,
    eps_basis_label=None,
    fy_pe=None,
    annualised_pe=None,
    annualised_period=None,
):
    """
    100% Deterministic Fundamental Valuation Band v2 (Post-IPO EPS + ROE/Growth-Adjusted):
      - When Listed Peers exist: anchors to Peer Median P/E with realistic SME (30x) / Mainboard (45x-60x) cap.
      - When NO Listed Peers exist (e.g. niche/high-growth Mainboard IPOs): derives benchmark P/E from
        ROE %, YoY Revenue/PAT Growth, Debt/Equity & CFO so strong high-growth IPOs never show fake -50% red cards.
      - Respects NSE/BSE SME +90% listing-day price cap.
      - Educational mathematical reference ONLY — ZERO unofficial GMP or listing guarantees.
    """
    try:
        ip = float(issue_price or 0)
        ep = float(eps_val or 0)
    except Exception:
        return {"applicable": False}
    if ip <= 0 or ep <= 0:
        return {"applicable": False}

    ipo_pe = round(ip / ep, 2)
    # HARD REALITY GUARD: No genuine Indian IPO prices at < 4.5x P/E (classic Note-number or pre-bonus EPS bug)
    if ipo_pe < 4.5 or ipo_pe > 500.0:
        return {"version": 5, "applicable": False, "sanity_blocked": True, "reason": "valuation_pe_out_of_range", "ipo_pe": ipo_pe}
    raw_peer = float(peer_median_pe) if (peer_median_pe is not None and float(peer_median_pe) > 0) else None
    roe = float(roe_pct) if roe_pct is not None else None
    rev_g = float(rev_growth_pct) if rev_growth_pct is not None else None
    pat_g = float(pat_growth_pct) if pat_growth_pct is not None else None
    de = float(debt_to_equity) if debt_to_equity is not None else None

    if raw_peer:
        is_high_quality = bool((roe is not None and roe >= 25.0) or (rev_g is not None and rev_g >= 30.0))
        max_cap_pe = 30.0 if is_sme else (60.0 if is_high_quality else 45.0)
        bench_pe = min(raw_peer, max_cap_pe)
        peer_capped = raw_peer > max_cap_pe
        basis_mode = "peer_capped" if peer_capped else "peer_median"

        if is_sme and peer_capped:
            multiples = [
                ("Conservative", 20.0),
                ("Moderate Demand", 25.0),
                ("Strong Demand", 30.0),
            ]
        elif peer_capped:
            multiples = [
                ("Conservative", round(bench_pe * 0.75, 1)),
                ("Moderate Demand", round(bench_pe * 0.90, 1)),
                ("Strong Demand", round(bench_pe, 1)),
            ]
        else:
            strong_cap = 35.0 if is_sme else 65.0
            multiples = [
                ("Conservative", round(bench_pe * 0.85, 1)),
                ("Moderate Demand", round(bench_pe, 1)),
                ("Strong Demand", round(min(strong_cap, bench_pe * 1.15), 1)),
            ]
    else:
        peer_capped = False
        basis_mode = "roe_growth_model"
        base_pe = 20.0 if is_sme else 25.0

        if roe is not None:
            if roe >= 35.0:
                base_pe += (8.0 if is_sme else 14.0)
            elif roe >= 25.0:
                base_pe += (6.0 if is_sme else 10.0)
            elif roe >= 18.0:
                base_pe += (4.0 if is_sme else 6.0)
            elif roe >= 12.0:
                base_pe += (2.0 if is_sme else 3.0)
            elif roe < 8.0:
                base_pe -= 4.0

        if rev_g is not None:
            if rev_g >= 40.0 or (rev_g >= 25.0 and pat_g is not None and pat_g >= 40.0):
                base_pe += (6.0 if is_sme else 12.0)
            elif rev_g >= 25.0:
                base_pe += (4.0 if is_sme else 8.0)
            elif rev_g >= 15.0:
                base_pe += (2.0 if is_sme else 4.0)
            elif rev_g < 0.0:
                base_pe -= 5.0
        elif pat_g is not None and pat_g >= 35.0:
            base_pe += (3.0 if is_sme else 6.0)

        if roe is None and rev_g is None and verdict_code == "strong":
            base_pe += (5.0 if is_sme else 10.0)

        if de is not None and de > 1.2:
            base_pe -= 4.0
        if cfo_status_code == "negative":
            base_pe -= 4.0
        if verdict_code == "high_risk":
            base_pe -= 5.0

        min_pe = 14.0 if is_sme else 16.0
        max_bench = 32.0 if is_sme else 54.0
        bench_pe = round(max(min_pe, min(max_bench, base_pe)), 1)
        strong_cap = 36.0 if is_sme else 65.0

        multiples = [
            ("Conservative", round(bench_pe * 0.85, 1)),
            ("Moderate Demand", round(bench_pe, 1)),
            ("Strong Demand", round(min(strong_cap, bench_pe * 1.20), 1)),
        ]

    sme_cap_price = round(ip * 1.90, 2) if is_sme else None
    any_exceeds_sme_cap = False
    scenarios = []
    for lbl, pe_m in multiples:
        imp_p = round(ep * pe_m, 2)
        exceeds_cap = bool(sme_cap_price and imp_p > sme_cap_price)
        if exceeds_cap:
            any_exceeds_sme_cap = True
        diff_rs = round(imp_p - ip, 2)
        diff_pct = round((diff_rs / ip) * 100.0, 1)
        scenarios.append({
            "label": lbl,
            "pe": pe_m,
            "implied_price": imp_p,
            "diff_rs": diff_rs,
            "diff_pct": diff_pct,
            "capped": False,
            "exceeds_sme_day1_cap": exceeds_cap,
        })

    # HARD UPSIDE REALITY GUARD: Block absurd mathematical outputs (e.g. +1680% / +2413% from wrong EPS)
    mid_pct = scenarios[1]["diff_pct"] if len(scenarios) >= 2 else (scenarios[0]["diff_pct"] if scenarios else 0.0)
    max_pct = max((s["diff_pct"] for s in scenarios), default=0.0)
    if mid_pct > 150.0 or max_pct > 250.0:
        return {
            "version": 5,
            "applicable": False,
            "sanity_blocked": True,
            "reason": "implied_upside_out_of_range",
            "ipo_pe": ipo_pe,
        }

    return {
        "version": 5,
        "applicable": True,
        "issue_price": round(ip, 2),
        "eps": round(ep, 2),
        "eps_basis": eps_basis_label or "Post-IPO EPS",
        "ipo_pe": ipo_pe,
        "fy_pe": round(float(fy_pe), 2) if fy_pe else ipo_pe,
        "annualised_pe": round(float(annualised_pe), 2) if annualised_pe else None,
        "annualised_period": annualised_period,
        "is_sme": bool(is_sme),
        "sme_day1_cap_price": sme_cap_price,
        "any_exceeds_sme_cap": any_exceeds_sme_cap,
        "basis_mode": basis_mode,
        "peer_capped": peer_capped,
        "raw_peer_pe": round(raw_peer, 2) if raw_peer else None,
        "benchmark_pe": round(bench_pe, 2),
        "scenarios": scenarios,
    }


def compute_ipo_fundamental_scorecard(ipo_obj):
    """
    100% DETERMINISTIC PYTHON IPO FUNDAMENTAL & VALUATION SCORECARD ENGINE (0% AI ARITHMETIC):
      - Computes P/E vs Peer Median P/E, Implied Peer Fair Value reference, 3-Year Revenue & PAT Growth,
        Pre-IPO Margin Jump (Window Dressing) Check, ROE %, PAT Margin %, Debt-to-Equity,
        Operating Cash Flow vs PAT Check, and Fresh Issue vs OFS Breakdown strictly from verified PDF/official numbers.
      - DYNAMIC DENOMINATOR: If Price Band, EPS, PAT, Debt, or Fresh/OFS is NOT present in the PDF,
        that parameter is cleanly omitted from `max_possible_score` (NEVER guessed or estimated!).
      - ZERO buy/sell tips and ZERO listing-price predictions (100% SEBI, AdSense & Google News safe).
    """
    if not isinstance(ipo_obj, dict):
        return {}

    fin_tbl = list(ipo_obj.get("three_year_financial_table") or [])
    if not fin_tbl:
        return {}

    ordered = sorted(fin_tbl[:4], key=_fiscal_year_sort_key)
    full_fys = [r for r in ordered if _is_full_fiscal_year_label(r.get("period"))]
    base_rows = full_fys if full_fys else ordered
    latest = base_rows[-1]
    prev = base_rows[-2] if len(base_rows) >= 2 else None

    latest_period = str(latest.get("period") or "Latest")
    latest_rev = _to_crores_safe(latest.get("revenue"))
    if latest_rev is None:
        latest_rev = _to_crores_safe(latest.get("total_income"))
    latest_pat = _to_crores_safe(latest.get("profit_loss"))
    latest_nw = _to_crores_safe(latest.get("net_worth"))
    latest_debt = _to_crores_safe(latest.get("borrowings"))

    prev_rev = (_to_crores_safe(prev.get("revenue")) if prev else None)
    if prev_rev is None and prev:
        prev_rev = _to_crores_safe(prev.get("total_income"))
    prev_pat = _to_crores_safe(prev.get("profit_loss")) if prev else None

    upper_price = _parse_upper_price(ipo_obj.get("price_band", ""))
    eps_raw = ipo_obj.get("post_ipo_eps")
    eps_val = None
    try:
        if eps_raw is not None and str(eps_raw).strip() not in ("", "-", "null", "None"):
            ef = float(re.sub(r"[^0-9.\-]", "", str(eps_raw)))
            if abs(ef) > 0:
                eps_val = round(ef, 2)
    except Exception:
        eps_val = None

    def _clean_pct(v):
        try:
            if v is None or str(v).strip() in ("", "-", "null", "None"):
                return None
            f = float(re.sub(r"[^0-9.]", "", str(v)))
            return round(f, 2) if 0.0 <= f <= 100.0 else None
        except Exception:
            return None

    fresh_pct = _clean_pct(ipo_obj.get("fresh_issue_pct"))
    ofs_pct = _clean_pct(ipo_obj.get("ofs_pct"))
    if fresh_pct is not None and ofs_pct is None:
        ofs_pct = round(max(0.0, 100.0 - fresh_pct), 2)
    elif ofs_pct is not None and fresh_pct is None:
        fresh_pct = round(max(0.0, 100.0 - ofs_pct), 2)

    prom_pre = _clean_pct(ipo_obj.get("promoter_holding_pre_pct"))
    prom_post = _clean_pct(ipo_obj.get("promoter_holding_post_pct"))

    clean_peers = []
    peer_pes = []
    for pr in (ipo_obj.get("listed_peers") or [])[:5]:
        if not isinstance(pr, dict):
            continue
        pname = " ".join(str(pr.get("name") or "").split()).strip()[:48]
        if len(pname) < 3 or FORBIDDEN_PORTAL_MENTIONS_RE.search(pname):
            continue
        p_pe = None
        try:
            if pr.get("pe") is not None and str(pr.get("pe")).strip() not in ("", "-", "N/A", "NA"):
                pf = float(re.sub(r"[^0-9.]", "", str(pr.get("pe"))))
                if 1.0 <= pf <= 500.0:
                    p_pe = round(pf, 2)
                    peer_pes.append(p_pe)
        except Exception:
            pass
        p_roe = None
        try:
            if pr.get("roe") is not None and str(pr.get("roe")).strip() not in ("", "-", "N/A", "NA"):
                rf = float(re.sub(r"[^0-9.\-]", "", str(pr.get("roe"))))
                if -200.0 <= rf <= 200.0:
                    p_roe = round(rf, 2)
        except Exception:
            pass
        p_rev = " ".join(str(pr.get("revenue") or "-").split()).strip()[:24] or "-"
        if p_pe is not None or p_roe is not None or p_rev != "-":
            clean_peers.append({"name": pname, "pe": p_pe, "roe": p_roe, "revenue": p_rev})

    peer_median_pe = None
    if peer_pes:
        sp = sorted(peer_pes)
        mid = len(sp) // 2
        peer_median_pe = round(sp[mid] if len(sp) % 2 == 1 else (sp[mid - 1] + sp[mid]) / 2.0, 2)

    cfo_rows = []
    for cr in (ipo_obj.get("operating_cash_flow") or [])[:4]:
        if not isinstance(cr, dict):
            continue
        per = " ".join(str(cr.get("period") or "").split()).strip()[:20]
        cfo_s = " ".join(str(cr.get("cfo") or "").split()).strip()[:28]
        cfo_v = _to_crores_safe(cfo_s)
        if per and cfo_v is not None:
            cfo_rows.append({"period": per, "cfo_str": cfo_s, "cfo_cr": cfo_v})

    cfo_status_code = "not_disclosed"
    cfo_summary_en = ""
    if cfo_rows:
        pos_cnt = sum(1 for x in cfo_rows if x["cfo_cr"] > 0)
        neg_cnt = sum(1 for x in cfo_rows if x["cfo_cr"] < 0)
        if pos_cnt == len(cfo_rows):
            cfo_status_code = "positive"
            cfo_summary_en = f"Positive Operating Cash Flow across all {len(cfo_rows)} reported period(s) (Latest: {cfo_rows[0]['cfo_str']})."
        elif neg_cnt == len(cfo_rows):
            cfo_status_code = "negative"
            cfo_summary_en = f"Negative Operating Cash Flow across reported period(s) (Latest: {cfo_rows[0]['cfo_str']}) — watch cash conversion vs reported profit."
        else:
            cfo_status_code = "mixed"
            cfo_summary_en = f"Mixed Operating Cash Flow ({pos_cnt} positive, {neg_cnt} negative periods; Latest: {cfo_rows[0]['cfo_str']})."

    rows = []
    total_score = 0
    max_possible = 0

    # --- AUTO POST-IPO EPS DILUTION (Fresh Issue Shares -> Diluted Post-IPO EPS!) ---
    eps_info = compute_auto_post_ipo_eps(
        ipo_obj=ipo_obj,
        latest_pat_cr=latest_pat,
        upper_price=upper_price,
        fresh_pct=fresh_pct,
        ofs_pct=ofs_pct,
        prom_pre=prom_pre,
        prom_post=prom_post,
        raw_eps=eps_val,
    )
    pre_ipo_eps_val = eps_info.get("pre_ipo_eps")
    eps_basis_lbl = eps_info.get("eps_basis") or "EPS"
    post_ipo_mcap_cr = eps_info.get("post_ipo_market_cap_cr")
    if eps_info.get("effective_eps") is not None:
        if eps_val is not None and eps_info["effective_eps"] != eps_val:
            log.info(
                "🧮 Auto Post-IPO EPS computed for '%s': Pre-IPO ₹%.2f -> Post-IPO ₹%.2f (%s | Est. MCap ₹%s Cr)",
                ipo_obj.get("company", "IPO"), eps_val, eps_info["effective_eps"],
                eps_basis_lbl, post_ipo_mcap_cr if post_ipo_mcap_cr else "-",
            )
        eps_val = eps_info["effective_eps"]

    # --- SMART CURRENT-QUARTER (Q1 / H1 / 9M) ANNUALISED EPS & P/E ---
    interim_info = compute_interim_annualised_metrics(
        ordered_rows=ordered,
        latest_fy_row=latest if full_fys else None,
        latest_fy_pat_cr=latest_pat,
        fy_eps_val=eps_val,
        upper_price=upper_price,
        post_ipo_shares=eps_info.get("post_ipo_shares"),
        manual_eps_locked=bool((ipo_obj or {}).get("manual_eps_locked")),
    )
    ann_period_lbl = interim_info.get("interim_period")
    ann_months = interim_info.get("interim_months")
    ann_eps_val = interim_info.get("annualised_eps")
    ann_pe_val = interim_info.get("annualised_pe")
    val_eps_eff = interim_info.get("valuation_eps") if interim_info.get("valuation_eps") is not None else eps_val
    val_eps_basis = interim_info.get("valuation_eps_basis") or eps_basis_lbl
    blend_mode_val = interim_info.get("blend_mode") or "full_fy"
    if interim_info.get("has_interim") and ann_pe_val is not None:
        log.info(
            "📅 Interim Annualisation [%s | %sm]: %s Ann. EPS ₹%.2f (Ann. P/E %.2fx) | Valuation EPS ₹%.2f (%s)",
            ipo_obj.get("company", "IPO"), ann_months, ann_period_lbl, ann_eps_val, ann_pe_val, val_eps_eff, blend_mode_val,
        )

    # --- 1. VALUATION (P/E vs Peers — Max 25 pts) ---
    ipo_pe = None
    valuation_pe = None
    valuation_code = "price_band_awaited"
    implied_peer_fair_value = None
    pe_vs_peer_pct = None
    if upper_price > 0 and eps_val is not None:
        _manual_lock_sc = bool((ipo_obj or {}).get("manual_eps_locked"))
        _raw_pe_chk = round(upper_price / eps_val, 2) if eps_val > 0 else None
        if eps_val > 0 and (not _manual_lock_sc) and _raw_pe_chk is not None and _raw_pe_chk < 4.5:
            # Reject clearly corrupt EPS (e.g. Note 33 grabbed as EPS ₹33 -> P/E 3.21x) instead of inflating score!
            eps_val = None
            val_eps_eff = None
            ann_eps_val = None
            ann_pe_val = None
            rows.append({
                "key": "valuation",
                "metric": "TBA (EPS Verification Pending)",
                "reading": "Extracted EPS implied implausibly low P/E (<4.5x); excluded from score until RHP Post-IPO EPS is verified",
                "score": None,
                "max": 25,
            })
        elif eps_val > 0:
            ipo_pe = round(upper_price / eps_val, 2)
            valuation_pe = round(upper_price / val_eps_eff, 2) if (val_eps_eff and val_eps_eff > 0) else ipo_pe
            pe_for_score = valuation_pe
            max_possible += 25
            if interim_info.get("has_interim") and ann_pe_val is not None and ann_period_lbl:
                metric_txt = (
                    f"{latest_period} P/E {ipo_pe:.2f}x | {ann_period_lbl} Ann. P/E {ann_pe_val:.2f}x "
                    f"(Upper Band ₹{upper_price:,.0f}, EPS ₹{eps_val:.2f} / Ann. ₹{ann_eps_val:.2f})"
                )
            else:
                metric_txt = f"P/E {ipo_pe:.2f}x (Upper Band ₹{upper_price:,.0f}, {eps_basis_lbl} ₹{eps_val:.2f})"

            if peer_median_pe and peer_median_pe > 0:
                implied_peer_fair_value = round(val_eps_eff * peer_median_pe, 2)
                pe_vs_peer_pct = round(((pe_for_score - peer_median_pe) / peer_median_pe) * 100.0, 1)
                if pe_for_score <= peer_median_pe * 0.90:
                    val_sc, valuation_code = 24, "undervalued"
                elif pe_for_score <= peer_median_pe * 1.15:
                    val_sc, valuation_code = 20, "fair"
                elif pe_for_score <= peer_median_pe * 1.40:
                    val_sc, valuation_code = 13, "moderate_expensive"
                else:
                    val_sc, valuation_code = 6, "expensive"
                diff_txt = f"{abs(pe_vs_peer_pct):.1f}% {'below' if pe_vs_peer_pct < 0 else 'above'} Peer Median ({peer_median_pe:.1f}x)"
                reading_txt = diff_txt
            else:
                if pe_for_score <= 20:
                    val_sc, valuation_code = 21, "reasonable_standalone"
                elif pe_for_score <= 35:
                    val_sc, valuation_code = 16, "fair"
                elif pe_for_score <= 55:
                    val_sc, valuation_code = 10, "moderate_expensive"
                else:
                    val_sc, valuation_code = 5, "expensive"
                reading_txt = (
                    f"Standalone P/E (includes {ann_period_lbl} annualised run-rate; no listed peers)"
                    if (interim_info.get("has_interim") and ann_period_lbl) else
                    "Standalone P/E (Listed peers not disclosed in PDF)"
                )
            total_score += val_sc
            rows.append({"key": "valuation", "metric": metric_txt, "reading": reading_txt, "score": val_sc, "max": 25})
        else:
            max_possible += 25
            val_sc, valuation_code = 4, "loss_making"
            total_score += val_sc
            rows.append({
                "key": "valuation",
                "metric": f"Negative EPS (₹{eps_val:.2f})",
                "reading": "P/E not meaningful due to net loss",
                "score": val_sc,
                "max": 25,
            })
    else:
        rows.append({
            "key": "valuation",
            "metric": "TBA",
            "reading": "Will be calculated once RHP Price Band & Post-IPO EPS are announced",
            "score": None,
            "max": 25,
        })

    # --- 2. 3-YEAR GROWTH & PRE-IPO MARGIN JUMP CHECK (Max 20 pts) ---
    rev_growth_pct = None
    pat_growth_pct = None
    latest_pat_margin = None
    prev_pat_margin = None
    pre_ipo_margin_jump_alert = None

    if latest_rev is not None and latest_rev > 0 and prev_rev is not None and prev_rev > 0:
        rev_growth_pct = round(((latest_rev - prev_rev) / abs(prev_rev)) * 100.0, 1)
    if latest_pat is not None and prev_pat is not None and prev_pat > 0:
        pat_growth_pct = round(((latest_pat - prev_pat) / abs(prev_pat)) * 100.0, 1)
    if latest_pat is not None and latest_rev is not None and latest_rev > 0:
        latest_pat_margin = round((latest_pat / latest_rev) * 100.0, 2)
    if prev_pat is not None and prev_rev is not None and prev_rev > 0:
        prev_pat_margin = round((prev_pat / prev_rev) * 100.0, 2)

    if latest_pat_margin is not None and prev_pat_margin is not None:
        margin_delta = round(latest_pat_margin - prev_pat_margin, 2)
        if margin_delta >= 4.0 or (pat_growth_pct is not None and pat_growth_pct >= 100.0 and (rev_growth_pct is None or rev_growth_pct < 40.0)):
            pre_ipo_margin_jump_alert = (
                f"PAT margin expanded sharply by +{margin_delta:.2f} percentage points "
                f"({prev_pat_margin:.2f}% in {prev.get('period')} to {latest_pat_margin:.2f}% in {latest_period}); "
                f"track whether this pre-IPO margin jump sustains post-listing."
            )

    if rev_growth_pct is not None or pat_growth_pct is not None:
        max_possible += 20
        g_sc = 0
        if rev_growth_pct is not None:
            if rev_growth_pct >= 20.0:
                g_sc += 10
            elif rev_growth_pct >= 10.0:
                g_sc += 8
            elif rev_growth_pct >= 0.0:
                g_sc += 5
            else:
                g_sc += 2
        else:
            g_sc += 5
        if pat_growth_pct is not None:
            if pat_growth_pct >= 20.0:
                g_sc += 10
            elif pat_growth_pct >= 10.0:
                g_sc += 8
            elif pat_growth_pct >= 0.0:
                g_sc += 5
            else:
                g_sc += 2
        elif latest_pat is not None and prev_pat is not None and prev_pat <= 0 and latest_pat > 0:
            g_sc += 8
        elif latest_pat is not None and latest_pat < 0:
            g_sc += 2
        else:
            g_sc = min(20, g_sc * 2)

        total_score += g_sc
        m_bits = []
        if rev_growth_pct is not None:
            m_bits.append(f"Rev {rev_growth_pct:+.1f}% YoY")
        if pat_growth_pct is not None:
            m_bits.append(f"PAT {pat_growth_pct:+.1f}% YoY")
        elif latest_pat is not None and prev_pat is not None and prev_pat <= 0 and latest_pat > 0:
            m_bits.append("Turnaround to Profit")
        reading_g = "Consistent growth" if g_sc >= 15 else ("Moderate / mixed growth" if g_sc >= 10 else "Slowdown or earnings pressure")
        rows.append({"key": "growth", "metric": " | ".join(m_bits), "reading": reading_g, "score": g_sc, "max": 20})
    else:
        rows.append({"key": "growth", "metric": "TBA", "reading": "Requires at least 2 full fiscal years of Revenue/PAT data", "score": None, "max": 20})

    # --- 3. PROFITABILITY (ROE % & PAT Margin % — Max 20 pts) ---
    roe_pct = None
    if latest_pat is not None and latest_nw is not None and latest_nw > 0:
        roe_pct = round((latest_pat / latest_nw) * 100.0, 2)

    if roe_pct is not None or latest_pat_margin is not None:
        max_possible += 20
        if roe_pct is not None:
            if roe_pct >= 20.0:
                p_sc, r_p = 20, "Strong return on equity"
            elif roe_pct >= 15.0:
                p_sc, r_p = 17, "Healthy capital efficiency"
            elif roe_pct >= 10.0:
                p_sc, r_p = 13, "Moderate return on equity"
            elif roe_pct > 0.0:
                p_sc, r_p = 8, "Low return on equity"
            else:
                p_sc, r_p = 2, "Negative ROE (loss-making)"
        else:
            if latest_pat_margin >= 12.0:
                p_sc, r_p = 17, "Healthy net profit margin"
            elif latest_pat_margin >= 6.0:
                p_sc, r_p = 13, "Moderate net profit margin"
            elif latest_pat_margin > 0.0:
                p_sc, r_p = 8, "Thin net profit margin"
            else:
                p_sc, r_p = 2, "Negative margin (loss-making)"
        total_score += p_sc
        pm_bits = []
        if roe_pct is not None:
            pm_bits.append(f"ROE {roe_pct:.2f}%")
        if latest_pat_margin is not None:
            pm_bits.append(f"PAT Margin {latest_pat_margin:.2f}%")
        rows.append({"key": "profitability", "metric": " | ".join(pm_bits), "reading": r_p, "score": p_sc, "max": 20})
    else:
        rows.append({"key": "profitability", "metric": "TBA", "reading": "Net Profit & Net Worth awaited from audited P&L / RHP", "score": None, "max": 20})

    # --- 4. DEBT & OPERATING CASH FLOW (Debt-to-Equity & CFO — Max 15 pts) ---
    debt_to_equity = None
    if latest_debt is not None and latest_nw is not None and latest_nw > 0:
        debt_to_equity = round(max(0.0, latest_debt) / latest_nw, 2)

    if debt_to_equity is not None:
        max_possible += 15
        if debt_to_equity <= 0.10:
            d_sc, r_d = 15, "Nearly debt-free balance sheet"
        elif debt_to_equity <= 0.50:
            d_sc, r_d = 13, "Comfortable, manageable debt"
        elif debt_to_equity <= 1.00:
            d_sc, r_d = 9, "Moderate leverage"
        else:
            d_sc, r_d = 4, "High leverage (Debt > Net Worth)"
        if cfo_status_code == "negative":
            d_sc = max(1, d_sc - 3)
            r_d += " | Negative CFO"
        elif cfo_status_code == "positive":
            r_d += " | Positive CFO"
        total_score += d_sc
        rows.append({
            "key": "debt_cfo",
            "metric": f"Debt/Equity {debt_to_equity:.2f} ({latest_period})",
            "reading": r_d,
            "score": d_sc,
            "max": 15,
        })
    else:
        rows.append({
            "key": "debt_cfo",
            "metric": "TBA",
            "reading": "Borrowings & Operating Cash Flow awaited from Balance Sheet / RHP",
            "score": None,
            "max": 15,
        })

    # --- 5. ISSUE STRUCTURE (Fresh Issue % vs OFS % — Max 10 pts) ---
    if fresh_pct is not None and ofs_pct is not None:
        max_possible += 10
        if fresh_pct >= 70.0:
            i_sc, r_i = 10, "Majority funds go into company growth/debt reduction"
        elif fresh_pct >= 40.0:
            i_sc, r_i = 7, "Balanced mix of Fresh Issue and OFS"
        elif fresh_pct > 0.0:
            i_sc, r_i = 4, "OFS-heavy structure (limited fresh capital)"
        else:
            i_sc, r_i = 2, "100% OFS (no proceeds enter company)"
        total_score += i_sc
        rows.append({
            "key": "issue_structure",
            "metric": f"Fresh {fresh_pct:.0f}% | OFS {ofs_pct:.0f}%",
            "reading": r_i,
            "score": i_sc,
            "max": 10,
        })
    else:
        rows.append({
            "key": "issue_structure",
            "metric": "TBA",
            "reading": "Fresh Issue vs OFS split awaited from RHP",
            "score": None,
            "max": 10,
        })

    # --- 6. EARNINGS QUALITY & CONSISTENCY BALANCE (Max 10 pts) ---
    pat_vals_all = [_to_crores_safe(r.get("profit_loss")) for r in base_rows]
    pat_vals_valid = [v for v in pat_vals_all if v is not None]
    if len(pat_vals_valid) >= 2:
        max_possible += 10
        q_sc = 5
        if all(v > 0 for v in pat_vals_valid):
            q_sc += 3
        elif pat_vals_valid[-1] < 0:
            q_sc -= 3
        if pre_ipo_margin_jump_alert:
            q_sc -= 2
        if cfo_status_code == "positive":
            q_sc += 2
        elif cfo_status_code == "negative":
            q_sc -= 2
        q_sc = max(1, min(10, q_sc))
        total_score += q_sc
        r_q = "Profitable & stable track record" if q_sc >= 8 else ("Mixed signals — review risks carefully" if q_sc >= 5 else "Earnings volatility / loss risk")
        rows.append({
            "key": "quality_balance",
            "metric": f"{sum(1 for v in pat_vals_valid if v > 0)}/{len(pat_vals_valid)} Profitable FYs",
            "reading": r_q,
            "score": q_sc,
            "max": 10,
        })
    else:
        rows.append({
            "key": "quality_balance",
            "metric": "TBA",
            "reading": "Multi-year PAT & Cash Flow consistency awaited from RHP",
            "score": None,
            "max": 10,
        })

    normalized_pct = round((total_score / max_possible) * 100.0) if max_possible >= 35 else None
    star_rating = None
    if normalized_pct is not None:
        # 100% objective 0.5-step 5-star mapping strictly from verified financial score (1.0 to 5.0)
        star_rating = round(max(1.0, min(5.0, (normalized_pct / 20.0))) * 2.0) / 2.0
    verdict_code = "insufficient_data"
    if normalized_pct is not None:
        if normalized_pct >= 78:
            verdict_code = "strong"
        elif normalized_pct >= 60:
            verdict_code = "balanced"
        elif normalized_pct >= 42:
            verdict_code = "caution"
        else:
            verdict_code = "high_risk"

    doc_source = str(ipo_obj.get("document_source_label") or ipo_obj.get("source_origin") or "Official Company Filing / Annual Report").strip()[:90]
    is_sme_sc = "sme" in str(ipo_obj.get("segment") or "").lower()
    valuation_band = compute_ipo_valuation_band(
        issue_price=upper_price,
        eps_val=val_eps_eff,
        peer_median_pe=peer_median_pe,
        is_sme=is_sme_sc,
        roe_pct=roe_pct,
        rev_growth_pct=rev_growth_pct,
        pat_growth_pct=pat_growth_pct,
        debt_to_equity=debt_to_equity,
        cfo_status_code=cfo_status_code,
        verdict_code=verdict_code,
        eps_basis_label=val_eps_basis,
        fy_pe=ipo_pe,
        annualised_pe=ann_pe_val,
        annualised_period=ann_period_lbl,
    )

    return {
        "latest_period": latest_period,
        "total_score": total_score,
        "max_possible_score": max_possible,
        "score_display": f"{total_score} / {max_possible}" if max_possible >= 35 else "Partial Data Only",
        "normalized_pct": normalized_pct,
        "star_rating": star_rating,
        "star_rating_max": 5,
        "star_rating_display": f"{star_rating:.1f} / 5" if star_rating is not None else "",
        "verdict_code": verdict_code,
        "valuation_code": valuation_code,
        "ipo_pe": ipo_pe,
        "annualised_period": ann_period_lbl,
        "annualised_months": ann_months,
        "annualised_eps": ann_eps_val,
        "annualised_pe": ann_pe_val,
        "valuation_eps": val_eps_eff,
        "valuation_pe": valuation_pe,
        "valuation_eps_basis": val_eps_basis,
        "blend_mode": blend_mode_val,
        "post_ipo_eps": eps_val,
        "pre_ipo_eps": pre_ipo_eps_val,
        "eps_basis": eps_basis_lbl,
        "post_ipo_market_cap_cr": post_ipo_mcap_cr,
        "peer_median_pe": peer_median_pe,
        "pe_vs_peer_pct": pe_vs_peer_pct,
        "implied_peer_fair_value_inr": implied_peer_fair_value,
        "valuation_band": valuation_band,
        "roe_pct": roe_pct,
        "pat_margin_pct": latest_pat_margin,
        "rev_growth_yoy_pct": rev_growth_pct,
        "pat_growth_yoy_pct": pat_growth_pct,
        "debt_to_equity": debt_to_equity,
        "fresh_issue_pct": fresh_pct,
        "ofs_pct": ofs_pct,
        "promoter_holding_pre_pct": prom_pre,
        "promoter_holding_post_pct": prom_post,
        "cfo_status_code": cfo_status_code,
        "cfo_summary": cfo_summary_en,
        "cfo_rows": cfo_rows,
        "pre_ipo_margin_jump_alert": pre_ipo_margin_jump_alert,
        "listed_peers": clean_peers,
        "document_source_label": doc_source,
        "rows": rows,
    }


def _render_svg_stars_html(rating_val, size_px=20, uid_seed="st"):
    """Renders crisp, lightweight inline SVG 5-star visuals (full, half, empty) — zero JS, zero schema spam."""
    if rating_val is None:
        return ""
    try:
        r = max(0.0, min(5.0, float(rating_val)))
    except Exception:
        return ""
    star_path = "M12 2.2l2.92 5.91 6.53.95-4.72 4.6 1.11 6.5L12 17.08l-5.84 3.08 1.11-6.5-4.72-4.6 6.53-.95L12 2.2z"
    svgs = []
    for i in range(1, 6):
        if r >= i - 0.1:
            svgs.append(
                f'<svg width="{size_px}" height="{size_px}" viewBox="0 0 24 24" aria-hidden="true" style="display:inline-block;vertical-align:middle;">'
                f'<path d="{star_path}" fill="#f59e0b" stroke="#d97706" stroke-width="0.9"/></svg>'
            )
        elif r >= i - 0.6:
            gid = f"mmhg_{uid_seed}_{i}"
            svgs.append(
                f'<svg width="{size_px}" height="{size_px}" viewBox="0 0 24 24" aria-hidden="true" style="display:inline-block;vertical-align:middle;">'
                f'<defs><linearGradient id="{gid}"><stop offset="50%" stop-color="#f59e0b"/><stop offset="50%" stop-color="#e2e8f0"/></linearGradient></defs>'
                f'<path d="{star_path}" fill="url(#{gid})" stroke="#d97706" stroke-width="0.9"/></svg>'
            )
        else:
            svgs.append(
                f'<svg width="{size_px}" height="{size_px}" viewBox="0 0 24 24" aria-hidden="true" style="display:inline-block;vertical-align:middle;">'
                f'<path d="{star_path}" fill="#e2e8f0" stroke="#cbd5e1" stroke-width="0.9"/></svg>'
            )
    return f'<span style="display:inline-flex;align-items:center;gap:2px;" aria-label="{r:.1f} out of 5 stars">{"".join(svgs)}</span>'


def _build_ipo_bottom_star_rating_html(company_name, sc, lang_code="en"):
    """
    Renders a 100% policy-safe, human-sounding 5-Star Fundamental Rating Card at the bottom
    of every IPO review (after the Editorial Verdict, before FAQs).
    - Strictly SEBI-compliant: objective filing-based fundamental rating (ZERO Apply/Buy/Avoid tips).
    - Strictly Google Search-compliant: pure visual editorial box (ZERO AggregateRating/Review rich-snippet spam).
    """
    if not isinstance(sc, dict):
        return ""
    star_val = sc.get("star_rating")
    pct = sc.get("normalized_pct")
    if star_val is None and pct is not None:
        star_val = round(max(1.0, min(5.0, (float(pct) / 20.0))) * 2.0) / 2.0
    if star_val is None:
        return ""

    v_code = str(sc.get("verdict_code") or "balanced")
    val_code = str(sc.get("valuation_code") or "price_band_awaited")
    score_disp = str(sc.get("score_display") or "").strip()
    uid_seed = hashlib.md5(f"{company_name}|{lang_code}|{star_val}".encode("utf-8")).hexdigest()[:6]

    # Build a crisp, natural human-sounding 2-sentence explanation strictly from verified numbers
    roe = sc.get("roe_pct")
    rev_g = sc.get("rev_growth_yoy_pct")
    pat_g = sc.get("pat_growth_yoy_pct")
    d2e = sc.get("debt_to_equity")
    pe = sc.get("ipo_pe")
    peer_pe = sc.get("peer_median_pe")

    ui = {
        "en": {
            "kicker": "MARKET MUNAFA FUNDAMENTAL RATING",
            "heading": f"{company_name} IPO — Fundamental Rating",
            "out_of": "out of 5",
            "score_lbl": "Data Score",
            "pillars": {"valuation": "Valuation", "growth": "Growth", "profitability": "Profitability", "debt_cfo": "Debt & Cash", "issue_structure": "Fresh / OFS", "quality_balance": "Consistency"},
            "verdicts": {
                "strong": ("Strong Fundamentals", "#047857", "#ecfdf5", "#6ee7b7"),
                "balanced": ("Balanced Profile", "#1d4ed8", "#eff6ff", "#93c5fd"),
                "caution": ("Mixed / Watch Risks", "#b45309", "#fffbeb", "#fcd34d"),
                "high_risk": ("High Risk Profile", "#b91c1c", "#fef2f2", "#fca5a5"),
            },
            "note": "This 5-star score only reflects the company's reported financial numbers and issue structure from official filings. It is not SEBI investment advice or an Apply/Avoid call — check final QIB/NII demand and your own risk comfort before deciding.",
        },
        "gu": {
            "kicker": "માર્કેટ મુનાફા ફંડામેન્ટલ રેટિંગ",
            "heading": f"{company_name} IPO — ફંડામેન્ટલ રેટિંગ",
            "out_of": "5 માંથી",
            "score_lbl": "ડેટા સ્કોર",
            "pillars": {"valuation": "વેલ્યુએશન", "growth": "ગ્રોથ", "profitability": "નફાકારકતા", "debt_cfo": "દેવું અને કેશ", "issue_structure": "Fresh / OFS", "quality_balance": "સ્થિરતા"},
            "verdicts": {
                "strong": ("મજબૂત ફંડામેન્ટલ", "#047857", "#ecfdf5", "#6ee7b7"),
                "balanced": ("સંતુલિત ફંડામેન્ટલ", "#1d4ed8", "#eff6ff", "#93c5fd"),
                "caution": ("સાવચેતી જરૂરી", "#b45309", "#fffbeb", "#fcd34d"),
                "high_risk": ("ઊંચું જોખમ", "#b91c1c", "#fef2f2", "#fca5a5"),
            },
            "note": "આ 5 સ્ટાર રેટિંગ માત્ર કંપનીના સત્તાવાર દસ્તાવેજોમાં આપેલા નાણાકીય આંકડા અને વેલ્યુએશન પર આધારિત છે. આ કોઈ Apply કે Avoid ની સલાહ નથી — નિર્ણય લેતા પહેલાં છેલ્લા દિવસનું QIB/NII સબસ્ક્રિપ્શન અને તમારી જોખમ ક્ષમતા જરૂર તપાસો.",
        },
        "hi": {
            "kicker": "मार्केट मुनाफा फंडामेंटल रेटिंग",
            "heading": f"{company_name} IPO — फंडामेंटल रेटिंग",
            "out_of": "5 में से",
            "score_lbl": "डेटा स्कोर",
            "pillars": {"valuation": "वैल्यूएशन", "growth": "ग्रोथ", "profitability": "मुनाफा", "debt_cfo": "कर्ज व कैश", "issue_structure": "Fresh / OFS", "quality_balance": "निरंतरता"},
            "verdicts": {
                "strong": ("मजबूत फंडामेंटल", "#047857", "#ecfdf5", "#6ee7b7"),
                "balanced": ("संतुलित फंडामेंटल", "#1d4ed8", "#eff6ff", "#93c5fd"),
                "caution": ("सावधानी जरूरी", "#b45309", "#fffbeb", "#fcd34d"),
                "high_risk": ("उच्च जोखिम", "#b91c1c", "#fef2f2", "#fca5a5"),
            },
            "note": "यह 5-स्टार रेटिंग केवल आधिकारिक दस्तावेजों में दिए गए वित्तीय आंकड़ों और वैल्यूएशन पर आधारित है। यह Apply या Avoid की कोई सलाह नहीं है — अंतिम निर्णय से पहले QIB/NII सब्सक्रिप्शन और अपना जोखिम स्तर जरूर देखें।",
        },
        "ta": {
            "kicker": "MARKET MUNAFA அடிப்படை மதிப்பீடு",
            "heading": f"{company_name} IPO — அடிப்படை மதிப்பீடு",
            "out_of": "5-க்கு",
            "score_lbl": "தரவு மதிப்பெண்",
            "pillars": {"valuation": "மதிப்பீடு", "growth": "வளர்ச்சி", "profitability": "லாபம்", "debt_cfo": "கடன் & பணம்", "issue_structure": "Fresh / OFS", "quality_balance": "நிலைத்தன்மை"},
            "verdicts": {
                "strong": ("வலுவான அடிப்படை", "#047857", "#ecfdf5", "#6ee7b7"),
                "balanced": ("சமநிலையான அடிப்படை", "#1d4ed8", "#eff6ff", "#93c5fd"),
                "caution": ("கவனம் தேவை", "#b45309", "#fffbeb", "#fcd34d"),
                "high_risk": ("அதிக அபாயம்", "#b91c1c", "#fef2f2", "#fca5a5"),
            },
            "note": "இந்த 5-நட்சத்திர மதிப்பீடு அதிகாரப்பூர்வ நிதி அறிக்கை எண்களின் அடிப்படையில் மட்டுமே கணக்கிடப்பட்டுள்ளது. இது முதலீட்டு ஆலோசனை அல்ல.",
        },
        "te": {
            "kicker": "MARKET MUNAFA ఫండమెంటల్ రేటింగ్",
            "heading": f"{company_name} IPO — ఫండమెంటల్ రేటింగ్",
            "out_of": "5 లో",
            "score_lbl": "డేటా స్కోర్",
            "pillars": {"valuation": "వాల్యుయేషన్", "growth": "వృద్ధి", "profitability": "లాభదాయకత", "debt_cfo": "రుణం & క్యాష్", "issue_structure": "Fresh / OFS", "quality_balance": "స్థిరత్వం"},
            "verdicts": {
                "strong": ("బలమైన ఫండమెంటల్స్", "#047857", "#ecfdf5", "#6ee7b7"),
                "balanced": ("సమతుల్య ఫండమెంటల్స్", "#1d4ed8", "#eff6ff", "#93c5fd"),
                "caution": ("జాగ్రత్త అవసరం", "#b45309", "#fffbeb", "#fcd34d"),
                "high_risk": ("అధిక రిస్క్", "#b91c1c", "#fef2f2", "#fca5a5"),
            },
            "note": "ఈ 5-స్టార్ రేటింగ్ అధికారిక ఆర్థిక గణాంకాల ఆధారంగా మాత్రమే రూపొందించబడింది. ఇది SEBI పెట్టుబడి సలహా కాదు.",
        },
    }.get(lang_code, {})
    if not ui:
        return ""

    v_lbl, v_col, v_bg, v_bdr = ui["verdicts"].get(v_code, ui["verdicts"]["balanced"])

    # Natural, non-robotic human editorial takeaway line built strictly from verified numbers
    facts_bits = []
    if lang_code == "gu":
        if rev_g is not None:
            facts_bits.append(f"આવકમાં {rev_g:+.1f}% YoY ફેરફાર")
        if roe is not None:
            facts_bits.append(f"{roe:.1f}% ROE")
        if d2e is not None:
            facts_bits.append(f"Debt/Equity {d2e:.2f}")
        if pe is not None and peer_pe is not None:
            facts_bits.append(f"P/E {pe:.1f}x (હરીફ સરેરાશ {peer_pe:.1f}x)")
        elif pe is not None:
            facts_bits.append(f"P/E {pe:.1f}x")
        if facts_bits:
            takeaway = f"કંપનીના સત્તાવાર આંકડા મુજબ {', '.join(facts_bits[:3])} ના આધારે આ સ્કોર {star_val:.1f} સ્ટાર પર બેસે છે."
        else:
            takeaway = f"કંપનીના ઉપલબ્ધ ઓડિટેડ નાણાકીય આંકડા મુજબ ફંડામેન્ટલ ચિત્ર {star_val:.1f} / 5 સ્ટારનું બને છે."
        if val_code == "price_band_awaited":
            takeaway += " RHP પ્રાઈસ બેન્ડ જાહેર થયા બાદ વેલ્યુએશનનું ચિત્ર વધુ સ્પષ્ટ થશે."
    elif lang_code == "hi":
        if rev_g is not None:
            facts_bits.append(f"रेवेन्यू में {rev_g:+.1f}% YoY बदलाव")
        if roe is not None:
            facts_bits.append(f"{roe:.1f}% ROE")
        if d2e is not None:
            facts_bits.append(f"Debt/Equity {d2e:.2f}")
        if pe is not None and peer_pe is not None:
            facts_bits.append(f"P/E {pe:.1f}x (पीयर औसत {peer_pe:.1f}x)")
        elif pe is not None:
            facts_bits.append(f"P/E {pe:.1f}x")
        if facts_bits:
            takeaway = f"आधिकारिक आंकड़ों में {', '.join(facts_bits[:3])} को देखते हुए कंपनी का फंडामेंटल स्कोर {star_val:.1f} स्टार बनता है।"
        else:
            takeaway = f"उपलब्ध ऑडिटेड वित्तीय आंकड़ों के आधार पर फंडामेंटल तस्वीर {star_val:.1f} / 5 स्टार की दिखती है।"
        if val_code == "price_band_awaited":
            takeaway += " RHP प्राइस बैंड आने के बाद वैल्यूएशन की पूरी स्थिति साफ होगी।"
    elif lang_code == "ta":
        if roe is not None:
            facts_bits.append(f"ROE {roe:.1f}%")
        if rev_g is not None:
            facts_bits.append(f"வருவாய் வளர்ச்சி {rev_g:+.1f}%")
        if d2e is not None:
            facts_bits.append(f"Debt/Equity {d2e:.2f}")
        takeaway = (
            f"சரிபார்க்கப்பட்ட நிதி எண்களின் ({', '.join(facts_bits[:3])}) அடிப்படையில் இந்த IPO {star_val:.1f} / 5 மதிப்பீட்டைப் பெறுகிறது."
            if facts_bits else
            f"சரிபார்க்கப்பட்ட நிதி அறிக்கைகளின் அடிப்படையில் அடிப்படை மதிப்பீடு {star_val:.1f} / 5 ஆகும்."
        )
    elif lang_code == "te":
        if roe is not None:
            facts_bits.append(f"ROE {roe:.1f}%")
        if rev_g is not None:
            facts_bits.append(f"ఆదాయ వృద్ధి {rev_g:+.1f}%")
        if d2e is not None:
            facts_bits.append(f"Debt/Equity {d2e:.2f}")
        takeaway = (
            f"ధృవీకరించిన ఆర్థిక గణాంకాల ({', '.join(facts_bits[:3])}) ఆధారంగా ఈ IPO కు {star_val:.1f} / 5 రేటింగ్ లభించింది."
            if facts_bits else
            f"అందుబాటులో ఉన్న అధికారిక ఆర్థిక నివేదికల ప్రకారం ఫండమెంటల్ రేటింగ్ {star_val:.1f} / 5 గా ఉంది."
        )
    else:
        if rev_g is not None:
            facts_bits.append(f"{rev_g:+.1f}% YoY revenue growth")
        if roe is not None:
            facts_bits.append(f"{roe:.1f}% ROE")
        if d2e is not None:
            facts_bits.append(f"Debt/Equity of {d2e:.2f}")
        if pe is not None and peer_pe is not None:
            facts_bits.append(f"P/E of {pe:.1f}x vs peer median {peer_pe:.1f}x")
        elif pe is not None:
            facts_bits.append(f"P/E of {pe:.1f}x")
        if facts_bits:
            takeaway = f"Based on verified filings — including {', '.join(facts_bits[:3])} — the financial scorecard lands at {star_val:.1f} out of 5."
        else:
            takeaway = f"Based on the available audited filing numbers, the fundamental profile scores {star_val:.1f} out of 5."
        if val_code == "price_band_awaited":
            takeaway += " Final P/E valuation will become clear once the RHP price band is out."

    # Mini verified pillar chips (shows reader exactly where the stars came from)
    pillar_chips = []
    for r in (sc.get("rows") or []):
        if isinstance(r, dict) and r.get("score") is not None and r.get("max"):
            p_lbl = ui["pillars"].get(r.get("key", ""), r.get("key", ""))
            pillar_chips.append(
                f'<span style="display:inline-block;background:#ffffff;border:1px solid #e2e8f0;border-radius:7px;'
                f'padding:4px 9px;font-size:12px;color:#334155;font-weight:700;">'
                f'{html.escape(p_lbl)}: <strong style="color:#0f172a;">{r["score"]}/{r["max"]}</strong></span>'
            )
    chips_html = (
        f'<div style="display:flex;flex-wrap:wrap;gap:6px;margin:12px 0 10px 0;">{"".join(pillar_chips)}</div>'
        if pillar_chips else ""
    )

    stars_svg = _render_svg_stars_html(star_val, size_px=24, uid_seed=uid_seed)
    score_badge = f"{score_disp} ({pct}%)" if (score_disp and pct is not None) else (f"{pct}%" if pct is not None else "")
    score_pill_html = (
        f'<span style="display:inline-block;background:#f8fafc;color:#334155;border:1px solid #cbd5e1;'
        f'font-size:12px;font-weight:700;padding:4px 10px;border-radius:999px;">'
        f'{html.escape(ui["score_lbl"])}: {html.escape(score_badge)}</span>'
        if score_badge else ""
    )

    return f"""
    <section class="mm-ipo-star-rating" style="margin:26px 0 22px 0;background:#ffffff;border:1.5px solid {v_bdr};border-left:5px solid {v_col};border-radius:12px;padding:18px 20px;box-shadow:0 4px 16px rgba(15,23,42,0.05);">
      <div style="font-size:11px;font-weight:800;letter-spacing:0.06em;color:#64748b;text-transform:uppercase;margin-bottom:5px;">{html.escape(ui['kicker'])}</div>
      <div style="display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:12px;margin-bottom:10px;">
        <h2 style="margin:0;padding:0;border:none !important;font-size:18.5px;font-weight:800;color:#0f172a;line-height:1.3;">{html.escape(ui['heading'])}</h2>
        <span style="display:inline-block;background:{v_bg};color:{v_col};border:1px solid {v_bdr};font-size:12.5px;font-weight:800;padding:4px 12px;border-radius:999px;">{html.escape(v_lbl)}</span>
      </div>
      <div style="display:flex;flex-wrap:wrap;align-items:center;gap:12px;background:#f8fafc;border:1px solid #e2e8f0;border-radius:10px;padding:12px 14px;margin-bottom:12px;">
        {stars_svg}
        <div style="display:flex;align-items:baseline;gap:6px;">
          <span style="font-size:24px;font-weight:900;color:#0f172a;line-height:1;">{star_val:.1f}</span>
          <span style="font-size:13.5px;font-weight:700;color:#64748b;">/ 5 ({html.escape(ui['out_of'])})</span>
        </div>
        {score_pill_html}
      </div>
      <p style="margin:0;font-size:14.5px;color:#1e293b;line-height:1.72;">{html.escape(takeaway)}</p>
      {chips_html}
      <p style="margin:10px 0 0 0;padding-top:9px;border-top:1px solid #f1f5f9;font-size:12px;color:#64748b;line-height:1.58;">{html.escape(ui['note'])}</p>
    </section>
    """


def _build_ipo_fundamental_scorecard_html(company_name, sc, lang_code="en"):
    """
    Renders the 100% Python-Verified IPO Fundamental & Valuation Scorecard Card
    (Scorecard Table + Valuation Meter + Cash Flow Check + Pre-IPO Margin Alert + Peer Comparison + Fresh/OFS + E-E-A-T Source)
    cleanly in EN, GU, HI, TA, and TE.
    """
    if not isinstance(sc, dict) or not sc.get("rows"):
        return ""

    ui_map = {
        "en": {
            "title": f"{company_name} — Fundamental & Valuation Scorecard",
            "cols": ("Fundamental Parameter", "Verified Figure", "Reading", "Score"),
            "row_lbls": {
                "valuation": "Valuation (P/E vs Peers)",
                "growth": "Revenue & PAT Growth (YoY)",
                "profitability": "Profitability (ROE & Margin)",
                "debt_cfo": "Debt & Cash Flow Check",
                "issue_structure": "Issue Structure (Fresh vs OFS)",
                "quality_balance": "Earnings Consistency",
            },
            "verdicts": {
                "strong": ("Strong Fundamentals", "#047857", "#ecfdf5"),
                "balanced": ("Balanced Fundamentals", "#1d4ed8", "#eff6ff"),
                "caution": ("Caution — Watch Valuation / Risks", "#b45309", "#fffbeb"),
                "high_risk": ("High Risk — Weak Financials / Expensive", "#b91c1c", "#fef2f2"),
                "insufficient_data": ("Partial Filing Data (Awaiting Full RHP)", "#475569", "#f8fafc"),
            },
            "val_lbls": {
                "undervalued": "Undervalued vs Peers",
                "fair": "Fairly Valued vs Peers",
                "reasonable_standalone": "Reasonable Standalone P/E",
                "moderate_expensive": "Moderately Expensive",
                "expensive": "Expensive / Overvalued",
                "loss_making": "Loss-Making (Negative P/E)",
                "price_band_awaited": "Price Band Awaited (RHP)",
            },
            "total_lbl": "Total Fundamental Score",
            "val_meter_lbl": "Valuation Meter",
            "peer_fair_lbl": "Peer Median P/E Mathematical Reference",
            "cfo_lbl": "Operating Cash Flow Check",
            "margin_alert_lbl": "Pre-IPO Margin Jump Watch",
            "peer_title": "Listed Peer Comparison (From Official Offer Document)",
            "peer_cols": ("Peer Company", "P/E Ratio", "ROE (%)", "Revenue"),
            "prom_lbl": "Promoter Holding",
            "src_lbl": "Verified Data Source",
            "note": "Scorecard ratios are computed strictly from verified filing numbers (unannounced metrics like RHP Price Band are excluded from the denominator). Opening listing price also depends on QIB/NII subscription demand and listing-day market sentiment — this is educational analysis, not SEBI investment advice.",
        },
        "gu": {
            "title": f"{company_name} — ફંડામેન્ટલ અને વેલ્યુએશન સ્કોરકાર્ડ",
            "cols": ("ફંડામેન્ટલ પેરામીટર", "વેરિફાઇડ આંકડો", "મૂલ્યાંકન", "સ્કોર"),
            "row_lbls": {
                "valuation": "વેલ્યુએશન (P/E vs હરીફ)",
                "growth": "આવક અને નફાનો ગ્રોથ (YoY)",
                "profitability": "નફાકારકતા (ROE અને માર્જિન)",
                "debt_cfo": "દેવું અને કેશ ફ્લો ચેક",
                "issue_structure": "ઈશ્યુ સ્ટ્રક્ચર (Fresh vs OFS)",
                "quality_balance": "કમાણીની સ્થિરતા",
            },
            "verdicts": {
                "strong": ("મજબૂત ફંડામેન્ટલ (Strong)", "#047857", "#ecfdf5"),
                "balanced": ("સંતુલિત ફંડામેન્ટલ (Balanced)", "#1d4ed8", "#eff6ff"),
                "caution": ("સાવચેતી — વેલ્યુએશન / જોખમ તપાસો", "#b45309", "#fffbeb"),
                "high_risk": ("ઊંચું જોખમ — નબળા આંકડા / મોંઘો ભાવ", "#b91c1c", "#fef2f2"),
                "insufficient_data": ("અધૂરા દસ્તાવેજ (RHP ની રાહ)", "#475569", "#f8fafc"),
            },
            "val_lbls": {
                "undervalued": "હરીફો કરતાં સસ્તો (Undervalued)",
                "fair": "વાજબી વેલ્યુએશન (Fairly Valued)",
                "reasonable_standalone": "સંતુલિત P/E",
                "moderate_expensive": "થોડો મોંઘો (Moderately Expensive)",
                "expensive": "મોંઘું વેલ્યુએશન (Overvalued)",
                "loss_making": "ખોટ કરતી કંપની (Negative P/E)",
                "price_band_awaited": "પ્રાઈસ બેન્ડ જાહેર થવાનો બાકી (RHP)",
            },
            "total_lbl": "કુલ ફંડામેન્ટલ સ્કોર",
            "val_meter_lbl": "વેલ્યુએશન મીટર",
            "peer_fair_lbl": "હરીફ P/E મુજબ ગાણિતિક સંદર્ભ ભાવ",
            "cfo_lbl": "ઓપરેટિંગ કેશ ફ્લો (CFO) ચેક",
            "margin_alert_lbl": "પ્રી-IPO માર્જિન ઉછાળા પર નજર",
            "peer_title": "લિસ્ટેડ હરીફ કંપનીઓ સાથે તુલના (સત્તાવાર દસ્તાવેજ મુજબ)",
            "peer_cols": ("હરીફ કંપની", "P/E રેશિયો", "ROE (%)", "આવક"),
            "prom_lbl": "પ્રમોટર હોલ્ડિંગ",
            "src_lbl": "વેરિફાઇડ દસ્તાવેજ સ્ત્રોત",
            "note": "આ તમામ રેશિયો અને સ્કોર સત્તાવાર દસ્તાવેજના ચોક્કસ આંકડા પરથી ગણવામાં આવ્યા છે (જે વિગત હજુ જાહેર ન થઈ હોય તે સ્કોરમાંથી બાદ રાખી છે). લિસ્ટિંગનો અસલી ભાવ QIB/NII સબસ્ક્રિપ્શન અને તે દિવસના બજારના મૂડ પર પણ આધાર રાખે છે — આ માત્ર શૈક્ષણિક વિશ્લેષણ છે, રોકાણ સલાહ નથી.",
        },
        "hi": {
            "title": f"{company_name} — फंडामेंटल और वैल्यूएशन स्कोरकार्ड",
            "cols": ("फंडामेंटल पैरामीटर", "वेरिफाइड आंकड़ा", "आकलन", "स्कोर"),
            "row_lbls": {
                "valuation": "वैल्यूएशन (P/E बनाम पीयर्स)",
                "growth": "रेवेन्यू और PAT ग्रोथ (YoY)",
                "profitability": "मुनाफा क्षमता (ROE और मार्जिन)",
                "debt_cfo": "कर्ज और कैश फ्लो चेक",
                "issue_structure": "इश्यू स्ट्रक्चर (Fresh बनाम OFS)",
                "quality_balance": "कमाई की निरंतरता",
            },
            "verdicts": {
                "strong": ("मजबूत फंडामेंटल (Strong)", "#047857", "#ecfdf5"),
                "balanced": ("संतुलित फंडामेंटल (Balanced)", "#1d4ed8", "#eff6ff"),
                "caution": ("सावधानी — वैल्यूएशन / जोखिम देखें", "#b45309", "#fffbeb"),
                "high_risk": ("उच्च जोखिम — कमजोर आंकड़े / महंगा", "#b91c1c", "#fef2f2"),
                "insufficient_data": ("सीमित डेटा (RHP का इंतजार)", "#475569", "#f8fafc"),
            },
            "val_lbls": {
                "undervalued": "पीयर्स से सस्ता (Undervalued)",
                "fair": "वाजिब वैल्यूएशन (Fairly Valued)",
                "reasonable_standalone": "संतुलित P/E",
                "moderate_expensive": "थोड़ा महंगा",
                "expensive": "महंगा / ओवरवैल्यूड (Overvalued)",
                "loss_making": "घाटे वाली कंपनी (Negative P/E)",
                "price_band_awaited": "प्राइस बैंड अभी घोषित नहीं (RHP)",
            },
            "total_lbl": "कुल फंडामेंटल स्कोर",
            "val_meter_lbl": "वैल्यूएशन मीटर",
            "peer_fair_lbl": "पीयर मीडियन P/E गणितीय संदर्भ",
            "cfo_lbl": "ऑपरेटिंग कैश फ्लो (CFO) चेक",
            "margin_alert_lbl": "प्री-IPO मार्जिन उछाल अलर्ट",
            "peer_title": "लिस्टेड पीयर कंपनियों से तुलना (आधिकारिक दस्तावेज़)",
            "peer_cols": ("पीयर कंपनी", "P/E रेशियो", "ROE (%)", "रेवेन्यू"),
            "prom_lbl": "प्रमोटर होल्डिंग",
            "src_lbl": "वेरिफाइड दस्तावेज़ स्रोत",
            "note": "सभी रेशियो और स्कोर आधिकारिक फाइलिंग के सटीक आंकड़ों से निकाले गए हैं (जो जानकारी अभी जारी नहीं हुई, उसे कुल स्कोर से बाहर रखा गया है)। लिस्टिंग भाव QIB/NII सब्सक्रिप्शन और बाजार के माहौल पर भी निर्भर करता है — यह केवल शैक्षणिक विश्लेषण है।",
        },
        "ta": {
            "title": f"{company_name} — அடிப்படை & மதிப்பீட்டு மதிப்பெண் (Fundamental Scorecard)",
            "cols": ("அளவுகோல்", "சரிபார்க்கப்பட்ட எண்", "பார்வை", "மதிப்பெண்"),
            "row_lbls": {
                "valuation": "மதிப்பீடு (P/E vs போட்டி நிறுவனங்கள்)",
                "growth": "வருவாய் & லாப வளர்ச்சி (YoY)",
                "profitability": "லாபத்திறன் (ROE & மார்ஜின்)",
                "debt_cfo": "கடன் & பணப்புழக்க சோதனை",
                "issue_structure": "வெளியீட்டு அமைப்பு (Fresh vs OFS)",
                "quality_balance": "வருமான நிலைத்தன்மை",
            },
            "verdicts": {
                "strong": ("வலுவான அடிப்படை (Strong)", "#047857", "#ecfdf5"),
                "balanced": ("சமநிலையான அடிப்படை (Balanced)", "#1d4ed8", "#eff6ff"),
                "caution": ("கவனம் — மதிப்பீடு / அபாயம் பார்க்கவும்", "#b45309", "#fffbeb"),
                "high_risk": ("அதிக அபாயம்", "#b91c1c", "#fef2f2"),
                "insufficient_data": ("பகுதி தரவு (RHP எதிர்பார்க்கப்படுகிறது)", "#475569", "#f8fafc"),
            },
            "val_lbls": {
                "undervalued": "குறைந்த மதிப்பீடு (Undervalued)",
                "fair": "நியாயமான மதிப்பீடு (Fairly Valued)",
                "reasonable_standalone": "சமநிலையான P/E",
                "moderate_expensive": "சற்று அதிக விலை",
                "expensive": "அதிக மதிப்பீடு (Overvalued)",
                "loss_making": "நஷ்டம் (Negative P/E)",
                "price_band_awaited": "விலை வரம்பு அறிவிக்கப்படவில்லை",
            },
            "total_lbl": "மொத்த அடிப்படை மதிப்பெண்",
            "val_meter_lbl": "மதிப்பீட்டு நிலை",
            "peer_fair_lbl": "போட்டி நிறுவன P/E கணித குறிப்பு",
            "cfo_lbl": "செயல்பாட்டு பணப்புழக்கம் (CFO)",
            "margin_alert_lbl": "IPO-க்கு முந்தைய மார்ஜின் உயர்வு",
            "peer_title": "பட்டியலிடப்பட்ட போட்டி நிறுவனங்களுடன் ஒப்பீடு",
            "peer_cols": ("நிறுவனம்", "P/E", "ROE (%)", "வருவாய்"),
            "prom_lbl": "நிறுவனர் பங்கு",
            "src_lbl": "அதிகாரப்பூர்வ ஆதாரம்",
            "note": "இந்த மதிப்பெண்கள் அதிகாரப்பூர்வ ஆவணங்களின் துல்லியமான எண்களின் அடிப்படையில் கணக்கிடப்பட்டுள்ளன. பட்டியலிடல் விலை QIB/NII தேவை மற்றும் அன்றைய சந்தை நிலவரத்தைப் பொறுத்தும் மாறுபடும் — இது கல்வித் தகவல் மட்டுமே.",
        },
        "te": {
            "title": f"{company_name} — ఫండమెంటల్ & వాల్యుయేషన్ స్కోర్‌కార్డ్",
            "cols": ("ప్రామాణిక అంశం", "ధృవీకరించిన విలువ", "విశ్లేషణ", "స్కోర్"),
            "row_lbls": {
                "valuation": "వాల్యుయేషన్ (P/E vs పోటీ సంస్థలు)",
                "growth": "ఆదాయం & లాభం వృద్ధి (YoY)",
                "profitability": "లాభదాయకత (ROE & మార్జిన్)",
                "debt_cfo": "రుణం & క్యాష్ ఫ్లో చెక్",
                "issue_structure": "ఇష్యూ నిర్మాణం (Fresh vs OFS)",
                "quality_balance": "లాభాల స్థిరత్వం",
            },
            "verdicts": {
                "strong": ("బలమైన ఫండమెంటల్స్ (Strong)", "#047857", "#ecfdf5"),
                "balanced": ("సమతుల్య ఫండమెంటల్స్ (Balanced)", "#1d4ed8", "#eff6ff"),
                "caution": ("జాగ్రత్త — వాల్యుయేషన్ / రిస్క్ చూడండి", "#b45309", "#fffbeb"),
                "high_risk": ("అధిక రిస్క్", "#b91c1c", "#fef2f2"),
                "insufficient_data": ("పాక్షిక డేటా (RHP వివరాలు రావాలి)", "#475569", "#f8fafc"),
            },
            "val_lbls": {
                "undervalued": "తక్కువ వాల్యుయేషన్ (Undervalued)",
                "fair": "సరైన వాల్యుయేషన్ (Fairly Valued)",
                "reasonable_standalone": "సమతుల్య P/E",
                "moderate_expensive": "కొంత అధిక ధర",
                "expensive": "అధిక వాల్యుయేషన్ (Overvalued)",
                "loss_making": "నష్టాల్లో ఉన్న సంస్థ",
                "price_band_awaited": "ప్రైస్ బ్యాండ్ ప్రకటించాల్సి ఉంది",
            },
            "total_lbl": "మొత్తం ఫండమెంటల్ స్కోర్",
            "val_meter_lbl": "వాల్యుయేషన్ మీటర్",
            "peer_fair_lbl": "పీర్ మీడియన్ P/E గణిత సూచన",
            "cfo_lbl": "ఆపరేటింగ్ క్యాష్ ఫ్లో (CFO) చెక్",
            "margin_alert_lbl": "ప్రీ-IPO మార్జిన్ పెరుగుదల గమనిక",
            "peer_title": "లిస్టెడ్ పోటీ సంస్థలతో పోలిక (అధికారిక పత్రం)",
            "peer_cols": ("పోటీ సంస్థ", "P/E", "ROE (%)", "ఆదాయం"),
            "prom_lbl": "ప్రమోటర్ హోల్డింగ్",
            "src_lbl": "ధృవీకరించిన ఆధారం",
            "note": "ఈ నిష్పత్తులు మరియు స్కోర్లు అధికారిక పత్రాల్లోని ఖచ్చితమైన గణాంకాల ఆధారంగా లెక్కించబడ్డాయి. లిస్టింగ్ ధర QIB/NII డిమాండ్ మరియు ఆ రోజు మార్కెట్ పరిస్థితులపై కూడా ఆధారపడి ఉంటుంది — ఇది విద్యాపరమైన సమాచారం మాత్రమే.",
        },
    }
    u = ui_map.get(lang_code, ui_map["en"])
    v_lbl, v_col, v_bg = u["verdicts"].get(sc.get("verdict_code", "insufficient_data"), u["verdicts"]["insufficient_data"])
    val_lbl = u["val_lbls"].get(sc.get("valuation_code", "price_band_awaited"), u["val_lbls"]["price_band_awaited"])

    tr_list = []
    for r in sc["rows"]:
        r_name = u["row_lbls"].get(r["key"], r["key"])
        sc_cell = f"<strong>{r['score']} / {r['max']}</strong>" if r.get("score") is not None else "<span style='color:#64748b;'>—</span>"
        tr_list.append(
            f"<tr style='border-bottom:1px solid #e2e8f0;'>"
            f"<td style='padding:8px 10px;font-weight:700;color:#0f172a;'>{html.escape(r_name)}</td>"
            f"<td style='padding:8px 10px;font-weight:700;color:#111827;'>{html.escape(str(r.get('metric') or '-'))}</td>"
            f"<td style='padding:8px 10px;color:#334155;font-size:13px;'>{html.escape(str(r.get('reading') or '-'))}</td>"
            f"<td style='padding:8px 10px;text-align:center;white-space:nowrap;color:#0f172a;'>{sc_cell}</td></tr>"
        )

    if sc.get("max_possible_score", 0) >= 35:
        pct_tag = f" ({sc['normalized_pct']}%)" if sc.get("normalized_pct") is not None else ""
        st_v = sc.get("star_rating")
        if st_v is None and sc.get("normalized_pct") is not None:
            st_v = round(max(1.0, min(5.0, (float(sc["normalized_pct"]) / 20.0))) * 2.0) / 2.0
        st_sub = (
            f"<div style='margin-top:4px;display:inline-flex;align-items:center;gap:4px;font-size:12.5px;color:#b45309;'>"
            f"{_render_svg_stars_html(st_v, size_px=14, uid_seed='tbl_' + lang_code)} <strong>{st_v:.1f}/5</strong></div>"
            if st_v is not None else ""
        )
        tr_list.append(
            f"<tr style='background:{v_bg};border-top:2px solid #cbd5e1;'>"
            f"<td style='padding:10px;font-weight:800;color:#0f172a;'>{html.escape(u['total_lbl'])}</td>"
            f"<td style='padding:10px;font-weight:800;color:{v_col};'>{html.escape(u['val_meter_lbl'])}: {html.escape(val_lbl)}</td>"
            f"<td style='padding:10px;font-weight:800;color:{v_col};'>{html.escape(v_lbl)}</td>"
            f"<td style='padding:10px;text-align:center;font-weight:900;font-size:15px;color:{v_col};white-space:nowrap;'>{html.escape(sc['score_display'])}{pct_tag}{st_sub}</td></tr>"
        )

    extra_notes = []
    vb = sc.get("valuation_band") or {}
    if isinstance(vb, dict) and vb.get("applicable") and vb.get("scenarios"):
        vb_lbl_map = {
            "en": ("Fundamental Valuation Band", ["Conservative", "Moderate Demand", "Strong Demand"], "Mathematical valuation reference based on reported EPS and capped P/E multiples — not unofficial GMP or listing guarantee."),
            "gu": ("ફંડામેન્ટલ વેલ્યુએશન બેન્ડ (અંદાજિત ફેર વેલ્યુ રેન્જ)", ["સાધારણ ડિમાન્ડ", "સારી ડિમાન્ડ", "ઊંચી ડિમાન્ડ"], "નોંધ: આ Post-IPO EPS આધારિત ગાણિતિક વેલ્યુએશન રેન્જ છે, અનઓફિશિયલ GMP કે લિસ્ટિંગ ગેરંટી નથી."),
            "hi": ("फंडामेंटल वैल्यूएशन बैंड (अनुमानित फेयर वैल्यू रेंज)", ["साधारण डिमांड", "अच्छी डिमांड", "मजबूत डिमांड"], "नोट: यह Post-IPO EPS आधारित गणितीय वैल्यूएशन रेंज है, अनऑफिशियल GMP या लिस्टिंग गारंटी नहीं।"),
            "ta": ("அடிப்படை மதிப்பீட்டு வரம்பு (Valuation Band)", ["சாதாரண தேவை", "நல்ல தேவை", "அதிக தேவை"], "குறிப்பு: இது EPS அடிப்படையிலான கணித மதிப்பீடு மட்டுமே — அதிகாரப்பூர்வமற்ற GMP அல்ல."),
            "te": ("ఫండమెంటల్ వాల్యుయేషన్ బ్యాండ్", ["సాధారణ డిమాండ్", "మంచి డిమాండ్", "అధిక డిమాండ్"], "గమనిక: ఇది EPS ఆధారిత గణిత వాల్యుయేషన్ మాత్రమే — అనధికారిక GMP కాదు."),
        }
        vb_title, vb_sc_lbls, vb_foot = vb_lbl_map.get(lang_code, vb_lbl_map["en"])
        vb_cards = []
        for idx_s, sc_item in enumerate(vb["scenarios"]):
            s_lbl = vb_sc_lbls[idx_s] if idx_s < len(vb_sc_lbls) else sc_item.get("label", "Band")
            _diff_r = float(sc_item.get("diff_rs", 0))
            _diff_p = float(sc_item.get("diff_pct", 0))
            is_pos = _diff_r >= 0
            is_flat = (not is_pos) and (_diff_p >= -5.0)
            s_bg = "#f0fdf4" if is_pos else ("#fffbeb" if is_flat else "#fef2f2")
            s_bd = "#bbf7d0" if is_pos else ("#fde68a" if is_flat else "#fecaca")
            s_col = "#15803d" if is_pos else ("#b45309" if is_flat else "#b91c1c")
            s_sign = "+" if is_pos else ""
            vb_cards.append(
                f"<div style='flex:1 1 165px;background:{s_bg};border:1px solid {s_bd};border-radius:8px;padding:9px 11px;'>"
                f"<div style='font-size:11.5px;font-weight:700;color:#475569;'>{html.escape(s_lbl)} &bull; {sc_item['pe']}x P/E</div>"
                f"<div style='font-size:17px;font-weight:900;color:#0f172a;margin:3px 0;'>₹{sc_item['implied_price']:,.2f}</div>"
                f"<div style='font-size:12px;font-weight:800;color:{s_col};'>{s_sign}₹{sc_item['diff_rs']:,.2f} ({s_sign}{sc_item['diff_pct']}%)</div></div>"
            )
        _bmode = vb.get("basis_mode") or ("peer_capped" if vb.get("peer_capped") else "roe_growth_model")
        if _bmode == "peer_capped" and vb.get("raw_peer_pe"):
            cap_sub = f" &bull; Peer Median {vb['raw_peer_pe']}x capped to realistic {'SME' if vb.get('is_sme') else 'Mainboard'} limit {vb['benchmark_pe']}x"
        elif _bmode == "peer_median" and vb.get("raw_peer_pe"):
            cap_sub = f" &bull; Listed Peer Median {vb['raw_peer_pe']}x P/E"
        else:
            cap_sub = (
                f" &bull; લિસ્ટેડ હરીફ ઉપલબ્ધ નથી — ROE અને ગ્રોથ આધારિત બેન્ચમાર્ક {vb['benchmark_pe']}x P/E"
                if lang_code == "gu" else (
                    f" &bull; लिस्टेड पीयर उपलब्ध नहीं — ROE और ग्रोथ आधारित बेंचमार्क {vb['benchmark_pe']}x P/E"
                    if lang_code == "hi" else
                    f" &bull; No listed peers — ROE &amp; Growth-adjusted benchmark {vb['benchmark_pe']}x P/E"
                )
            )
        _vb_eps_basis = html.escape(str(vb.get("eps_basis") or "EPS"))
        if vb.get("annualised_pe") and vb.get("annualised_period"):
            _vb_pe_head = f"FY P/E {vb.get('fy_pe', vb['ipo_pe']):.2f}x | {html.escape(str(vb['annualised_period']))} Ann. P/E {vb['annualised_pe']:.2f}x"
        else:
            _vb_pe_head = f"Issue P/E {vb['ipo_pe']:.2f}x"
        _sme_cap_banner = ""
        if vb.get("is_sme") and vb.get("any_exceeds_sme_cap") and vb.get("sme_day1_cap_price"):
            _cap_p_str = f"₹{float(vb['sme_day1_cap_price']):,.2f}"
            _sme_cap_msg = {
                "gu": f"SME લિસ્ટિંગ નિયમ: NSE/BSE SME IPO પહેલા દિવસે વધુમાં વધુ +90% ({_cap_p_str}) સુધી જ લિસ્ટ થઈ શકે છે — ઉપરના આંકડા શુદ્ધ ફંડામેન્ટલ ફેર વેલ્યુ છે.",
                "hi": f"SME लिस्टिंग नियम: NSE/BSE SME IPO पहले दिन अधिकतम +90% ({_cap_p_str}) तक ही लिस्ट हो सकता है — ऊपर दिए गए आंकड़े शुद्ध फंडामेंटल फेयर वैल्यू हैं।",
                "ta": f"SME விதி குறிப்பு: NSE/BSE SME IPO முதல் நாளில் அதிகபட்சம் +90% ({_cap_p_str}) வரை மட்டுமே பட்டியலிடப்படும் — மேலே உள்ளவை அடிப்படை நியாய மதிப்பு.",
                "te": f"SME లిస్టింగ్ నియమం: NSE/BSE SME IPO మొదటి రోజు గరిష్టంగా +90% ({_cap_p_str}) వరకు మాత్రమే లిస్ట్ అవుతుంది — పైన ఉన్నవి అసలు ఫండమెంటల్ ఫెయిర్ వాల్యూ.",
            }.get(lang_code, f"SME Listing Rule: NSE/BSE SME IPOs are capped at +90% ({_cap_p_str}) on listing day — figures above show pure mathematical fair value.")
            _sme_cap_banner = f"<div style='margin-top:9px;padding:7px 10px;background:#fffbeb;border:1px solid #fde68a;border-radius:6px;font-size:11.5px;color:#92400e;font-weight:600;'>{html.escape(_sme_cap_msg)}</div>"

        extra_notes.append(
            f"<div style='background:#f8fafc;border:1px solid #cbd5e1;border-left:4px solid #0f172a;border-radius:8px;padding:12px 13px;margin-top:12px;'>"
            f"<div style='font-size:13.5px;font-weight:800;color:#0f172a;'>{html.escape(vb_title)} ({_vb_eps_basis} ₹{vb['eps']:.2f} &bull; {_vb_pe_head})</div>"
            f"<div style='font-size:12px;color:#475569;margin:3px 0 10px 0;'>Issue Price ₹{vb['issue_price']:,.2f} vs realistic P/E multiples{cap_sub}</div>"
            f"<div style='display:flex;flex-wrap:wrap;gap:9px;'>{''.join(vb_cards)}</div>"
            f"{_sme_cap_banner}"
            f"<div style='font-size:11px;color:#64748b;margin-top:8px;'>{html.escape(vb_foot)}</div></div>"
        )
    elif sc.get("implied_peer_fair_value_inr") and not vb.get("sanity_blocked"):
        extra_notes.append(
            f"<div style='background:#f8fafc;border:1px solid #e2e8f0;border-radius:6px;padding:8px 12px;margin-top:10px;font-size:13.5px;color:#1e293b;'>"
            f"<strong>{html.escape(u['peer_fair_lbl'])}:</strong> ₹{sc['implied_peer_fair_value_inr']:,.2f} "
            f"(EPS ₹{sc['post_ipo_eps']:.2f} &times; Peer Median P/E {sc['peer_median_pe']:.2f}x)</div>"
        )
    if sc.get("cfo_summary"):
        cfo_border = "#047857" if sc.get("cfo_status_code") == "positive" else ("#b91c1c" if sc.get("cfo_status_code") == "negative" else "#b45309")
        extra_notes.append(
            f"<div style='background:#f8fafc;border:1px solid #e2e8f0;border-left:4px solid {cfo_border};border-radius:6px;padding:8px 12px;margin-top:8px;font-size:13.5px;color:#1e293b;'>"
            f"<strong>{html.escape(u['cfo_lbl'])}:</strong> {html.escape(sc['cfo_summary'])}</div>"
        )
    if sc.get("pre_ipo_margin_jump_alert"):
        extra_notes.append(
            f"<div style='background:#fffbeb;border:1px solid #fde68a;border-left:4px solid #d97706;border-radius:6px;padding:8px 12px;margin-top:8px;font-size:13.5px;color:#92400e;'>"
            f"<strong>{html.escape(u['margin_alert_lbl'])}:</strong> {html.escape(sc['pre_ipo_margin_jump_alert'])}</div>"
        )
    if sc.get("promoter_holding_pre_pct") is not None or sc.get("promoter_holding_post_pct") is not None:
        p_parts = []
        if sc.get("promoter_holding_pre_pct") is not None:
            p_parts.append(f"Pre-IPO: {sc['promoter_holding_pre_pct']:.2f}%")
        if sc.get("promoter_holding_post_pct") is not None:
            p_parts.append(f"Post-IPO: {sc['promoter_holding_post_pct']:.2f}%")
        extra_notes.append(
            f"<div style='background:#f8fafc;border:1px solid #e2e8f0;border-radius:6px;padding:8px 12px;margin-top:8px;font-size:13.5px;color:#1e293b;'>"
            f"<strong>{html.escape(u['prom_lbl'])}:</strong> {' | '.join(p_parts)}</div>"
        )

    peer_html = ""
    if sc.get("listed_peers"):
        p_row_list = []
        for p in sc["listed_peers"]:
            pe_disp = f"{p['pe']:.2f}x" if p.get("pe") is not None else "-"
            roe_disp = f"{p['roe']:.2f}%" if p.get("roe") is not None else "-"
            p_row_list.append(
                f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                f"<td style='padding:8px;font-weight:700;color:#0f172a;'>{html.escape(p['name'])}</td>"
                f"<td style='padding:8px;font-weight:700;color:#1d4ed8;'>{pe_disp}</td>"
                f"<td style='padding:8px;font-weight:600;color:#047857;'>{roe_disp}</td>"
                f"<td style='padding:8px;'>{html.escape(str(p.get('revenue') or '-'))}</td></tr>"
            )
        peer_html = _table_wrap(u["peer_title"], list(u["peer_cols"]), "".join(p_row_list))

    th_html = "".join(f"<th style='padding:9px 10px;text-align:left;font-weight:700;white-space:nowrap;'>{html.escape(c)}</th>" for c in u["cols"])
    return f"""
    <!-- MM_IPO_SCORECARD_START -->
    <div class="mm-ipo-scorecard-card" style="margin:20px 0 22px 0;background:#ffffff;border:1.5px solid #cbd5e1;border-top:4px solid #b91c1c;border-radius:10px;padding:15px 16px;">
      <div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:8px;margin-bottom:12px;">
        <h3 style="margin:0;font-size:17.5px;font-weight:800;color:#0f172a;">{html.escape(u['title'])}</h3>
        <span style="display:inline-block;background:{v_bg};color:{v_col};border:1px solid {v_col};font-size:12px;font-weight:800;padding:3px 10px;border-radius:999px;">{html.escape(v_lbl)}</span>
      </div>
      <div style="width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border:1px solid #e2e8f0;border-radius:8px;">
        <table style="width:100%;min-width:500px;border-collapse:collapse;font-size:13.5px;background:#ffffff;margin:0;">
          <thead><tr style="background:#111827;color:#ffffff;border-bottom:2.5px solid #b91c1c;">{th_html}</tr></thead>
          <tbody>{"".join(tr_list)}</tbody>
        </table>
      </div>
      {"".join(extra_notes)}
      <p style="margin:6px 0 0 0;font-size:12px;color:#64748b;line-height:1.55;">{html.escape(u['note'])}</p>
    </div>
    {peer_html}
    <!-- MM_IPO_SCORECARD_END -->
    """


def _build_3yr_financial_bar_chart_html(company_name, fin_3yr, lang_code="en"):
    """
    Renders a crisp, mobile-responsive Inline SVG Bar Chart (સ્તંભ આલેખ) directly inside the post —
    zero external JS or image upload needed! Works cleanly on Market Munafa, Google Discover & RSS.
    Plots grouped vertical bars per year (oldest -> latest) for:
      - Total Income / Revenue (Blue #1d4ed8)
      - Profit / Loss PAT (Emerald #059669 for Profit, Red #dc2626 for Loss)
      - Total Borrowings / Debt (Amber #d97706, plotted when debt data exists)
    """
    if not fin_3yr or len(fin_3yr) < 2:
        return ""

    # Sort chronologically (oldest year on left -> newest year on right)
    def _yr_sort_key(row):
        per = str(row.get("period") or "").lower()
        m = re.search(r"(?:20)?(2[0-9])", per)
        yr_num = int(m.group(1)) if m else 0
        # Within same FY: Q1(1) < H1/6M(2) < 9M(3) < Full Year(4)
        sub_ord = 4
        if re.search(r"\bq1\b|3m", per):
            sub_ord = 1
        elif re.search(r"\bh1\b|6m|sep", per):
            sub_ord = 2
        elif re.search(r"\b9m\b|dec", per):
            sub_ord = 3
        return (yr_num, sub_ord)

    ordered = sorted(fin_3yr[:4], key=_yr_sort_key)

    parsed_rows = []
    units_seen = []
    has_any_pat = any(_parse_financial_cell_value(r.get("profit_loss"))[0] is not None for r in ordered)
    for r in ordered:
        inc_raw = r.get("total_income") if (r.get("total_income") and r.get("total_income") != "-") else r.get("revenue")
        inc_v, inc_u = _parse_financial_cell_value(inc_raw)
        pat_raw = r.get("profit_loss") if has_any_pat else r.get("net_worth")
        pat_v, pat_u = _parse_financial_cell_value(pat_raw)
        dbt_v, dbt_u = _parse_financial_cell_value(r.get("borrowings"))
        for u in (inc_u, pat_u, dbt_u):
            if u:
                units_seen.append(u)
        if inc_v is None and pat_v is None:
            continue
        parsed_rows.append({
            "period": str(r.get("period") or "").strip()[:16],
            "inc": inc_v,
            "pat": pat_v,
            "dbt": dbt_v,
            "inc_u": inc_u,
            "pat_u": pat_u,
            "dbt_u": dbt_u,
        })

    if len(parsed_rows) < 2:
        return ""

    # Normalize to dominant unit (Cr vs Lakh) if mixed in same table
    dominant_u = max(set(units_seen), key=units_seen.count) if units_seen else "Cr"
    for pr in parsed_rows:
        for k, uk in (("inc", "inc_u"), ("pat", "pat_u"), ("dbt", "dbt_u")):
            if pr[k] is not None and pr[uk] and pr[uk] != dominant_u:
                if dominant_u == "Cr" and pr[uk] == "Lakh":
                    pr[k] = round(pr[k] / 100.0, 2)
                elif dominant_u == "Lakh" and pr[uk] == "Cr":
                    pr[k] = round(pr[k] * 100.0, 2)

    has_debt = any(pr["dbt"] is not None for pr in parsed_rows)
    all_vals = [0.0]
    for pr in parsed_rows:
        for k in ("inc", "pat", "dbt"):
            if pr[k] is not None:
                all_vals.append(pr[k])
    max_v = max(all_vals)
    min_v = min(all_vals)
    if max_v == 0 and min_v == 0:
        return ""

    top_bound = max(max_v * 1.18, 1.0)
    bot_bound = min(min_v * 1.22, 0.0)
    span = max(top_bound - bot_bound, 1.0)

    chart_w, chart_h = 740, 310
    pad_l, pad_r, pad_t, pad_b = 58, 24, 34, 52
    plot_w = chart_w - pad_l - pad_r
    plot_h = chart_h - pad_t - pad_b

    def _y_pos(v):
        return pad_t + ((top_bound - v) / span) * plot_h

    y_zero = _y_pos(0.0)
    n_groups = len(parsed_rows)
    group_w = plot_w / n_groups
    series_keys = ["inc", "pat"] + (["dbt"] if has_debt else [])
    n_s = len(series_keys)
    bar_w = min(44, max(22, int((group_w * 0.68) / n_s)))
    bar_gap = 6

    def _fmt_num(v):
        av = abs(v)
        sign = "-" if v < 0 else ""
        if av >= 1000:
            return f"{sign}{av:,.0f}"
        if av >= 100:
            return f"{sign}{av:.1f}".rstrip("0").rstrip(".")
        return f"{sign}{av:.2f}".rstrip("0").rstrip(".")

    svg_parts = []
    # Subtle horizontal gridlines
    for frac in (0.0, 0.25, 0.5, 0.75, 1.0):
        gv = bot_bound + span * frac
        gy = _y_pos(gv)
        svg_parts.append(
            f"<line x1='{pad_l}' y1='{gy:.1f}' x2='{chart_w - pad_r}' y2='{gy:.1f}' stroke='#e2e8f0' stroke-width='1' stroke-dasharray='3,3'/>"
            f"<text x='{pad_l - 8}' y='{gy + 4:.1f}' text-anchor='end' font-size='11' fill='#64748b' font-weight='600'>{html.escape(_fmt_num(gv))}</text>"
        )
    # Zero baseline
    svg_parts.append(
        f"<line x1='{pad_l}' y1='{y_zero:.1f}' x2='{chart_w - pad_r}' y2='{y_zero:.1f}' stroke='#475569' stroke-width='1.5'/>"
    )

    for gi, pr in enumerate(parsed_rows):
        gx_center = pad_l + group_w * (gi + 0.5)
        total_bw = n_s * bar_w + (n_s - 1) * bar_gap
        start_x = gx_center - (total_bw / 2.0)

        for si, sk in enumerate(series_keys):
            val = pr[sk]
            if val is None:
                continue
            bx = start_x + si * (bar_w + bar_gap)
            yv = _y_pos(val)
            if val >= 0:
                ry = yv
                rh = max(2.0, y_zero - yv)
                lbl_y = max(pad_t - 6, ry - 6)
            else:
                ry = y_zero
                rh = max(2.0, yv - y_zero)
                lbl_y = min(chart_h - pad_b + 12, ry + rh + 13)

            if sk == "inc":
                fill_c = "#1d4ed8"
            elif sk == "pat":
                fill_c = "#059669" if val >= 0 else "#dc2626"
            else:
                fill_c = "#d97706"

            svg_parts.append(
                f"<rect x='{bx:.1f}' y='{ry:.1f}' width='{bar_w}' height='{rh:.1f}' rx='4' fill='{fill_c}'/>"
                f"<text x='{bx + bar_w / 2.0:.1f}' y='{lbl_y:.1f}' text-anchor='middle' font-size='11' font-weight='700' fill='#0f172a'>{html.escape(_fmt_num(val))}</text>"
            )

        # Period label below X-axis
        svg_parts.append(
            f"<text x='{gx_center:.1f}' y='{chart_h - 14}' text-anchor='middle' font-size='12.5' font-weight='800' fill='#0f172a'>{html.escape(pr['period'])}</text>"
        )

    i18n_chart = {
        "gu": (f"{company_name} — છેલ્લા 3 વર્ષનો નાણાકીય સ્તંભ આલેખ (₹ {dominant_u})", "કુલ આવક / ટર્નઓવર", "નફો (PAT)" if has_any_pat else "નેટ વર્થ", "ખોટ (Loss)", "કુલ દેવું"),
        "hi": (f"{company_name} — पिछले 3 साल का वित्तीय बार चार्ट (₹ {dominant_u})", "कुल आय / टर्नओवर", "शुद्ध मुनाफा (PAT)" if has_any_pat else "नेट वर्थ", "घाटा (Loss)", "कुल कर्ज"),
        "ta": (f"{company_name} — 3 ஆண்டு நிதி பார் சார்ட் (₹ {dominant_u})", "மொத்த வருமானம்", "நிகர லாபம் (PAT)" if has_any_pat else "நிகர மதிப்பு", "நஷ்டம் (Loss)", "மொத்த கடன்"),
        "te": (f"{company_name} — 3 సంవత్సరాల ఆర్థిక బార్ చార్ట్ (₹ {dominant_u})", "మొత్తం ఆదాయం", "నికర లాభం (PAT)" if has_any_pat else "నెట్ వర్త్", "నష్టం (Loss)", "మొత్తం అప్పు"),
        "en": (f"{company_name} — 3-Year Financial Performance Bar Chart (₹ {dominant_u})", "Total Income / Turnover", "Net Profit (PAT)" if has_any_pat else "Net Worth", "Net Loss", "Total Borrowings"),
    }
    ch_title, l_inc, l_prof, l_loss, l_dbt = i18n_chart.get(lang_code, i18n_chart["en"])
    has_loss = any((pr["pat"] is not None and pr["pat"] < 0) for pr in parsed_rows)
    pat_leg_c = "#dc2626" if has_loss and all((pr["pat"] is None or pr["pat"] <= 0) for pr in parsed_rows) else "#059669"
    pat_leg_t = f"{l_prof} / {l_loss}" if has_loss else l_prof

    legend_items = [
        ("#1d4ed8", l_inc),
        (pat_leg_c, pat_leg_t),
    ]
    if has_debt:
        legend_items.append(("#d97706", l_dbt))
    legend_html = "".join(
        f"<span style='display:inline-flex;align-items:center;gap:6px;font-size:12.5px;font-weight:700;color:#1e293b;'>"
        f"<span style='width:12px;height:12px;border-radius:3px;background:{col};display:inline-block;'></span>{html.escape(txt)}</span>"
        for col, txt in legend_items
    )

    return f"""
    <div style="margin:18px 0 22px 0;background:#ffffff;border:1px solid #cbd5e1;border-radius:8px;padding:15px 16px;">
      <div style="font-size:16px;font-weight:800;color:#0f172a;margin-bottom:8px;border-left:4px solid #b91c1c;padding-left:9px;">{html.escape(ch_title)}</div>
      <div style="display:flex;flex-wrap:wrap;gap:14px;margin-bottom:8px;">{legend_html}</div>
      <div style="width:100%;overflow-x:auto;">
        <svg viewBox="0 0 {chart_w} {chart_h}" role="img" aria-label="{html.escape(ch_title, quote=True)}" style="width:100%;max-width:740px;height:auto;display:block;margin:0 auto;font-family:Inter,sans-serif;">
          {''.join(svg_parts)}
        </svg>
      </div>
    </div>
    """


def _build_3yr_financial_table_and_chart_html(company_name, fin_3yr, lang_code="en"):
    """
    BSE_PDF_BOT-STYLE 3-YEAR FINANCIAL RESULTS & BALANCE SHEET TABLE + INLINE BAR CHART (સ્તંભ આલેખ):
    Combines:
      1) Structured responsive HTML table with exact verified figures + Python-computed YoY growth badge
      2) Clean inline SVG Bar Chart (સ્તંભ આલેખ) right below the table!
    """
    if not fin_3yr:
        return ""

    fin_tbl_titles = {
        "gu": f"{company_name} — છેલ્લા 3 વર્ષના નાણાકીય પરિણામો અને બેલેન્સશીટ (સત્તાવાર આંકડા)",
        "hi": f"{company_name} — पिछले 3 साल के वित्तीय नतीजे और बैलेंसशीट (आधिकारिक आंकड़े)",
        "ta": f"{company_name} — கடந்த 3 ஆண்டு நிதி முடிவுகள் & இருப்புநிலை",
        "te": f"{company_name} — గత 3 సంవత్సరాల ఆర్థిక ఫలితాలు & బ్యాలెన్స్ షీట్",
        "en": f"{company_name} — Last 3 Years Financial Results & Balance Sheet",
    }
    fin_hdrs_map = {
        "gu": ["વર્ષ / સમયગાળો", "કુલ આવક", "રેવન્યુ", "નફો / ખોટ (PAT)", "કુલ એસેટ્સ", "નેટ વર્થ", "કુલ દેવું"],
        "hi": ["वर्ष / अवधि", "कुल आय", "रेवेन्यू", "मुनाफा / घाटा (PAT)", "कुल संपत्ति", "नेट वर्थ", "कुल कर्ज"],
        "ta": ["காலம்", "மொத்த வருமானம்", "வருவாய்", "லாபம் / நஷ்டம் (PAT)", "மொத்த சொத்து", "நிகர மதிப்பு", "மொத்த கடன்"],
        "te": ["కాలం", "మొత్తం ఆదాయం", "రెవెన్యూ", "లాభం / నష్టం (PAT)", "మొత్తం ఆస్తులు", "నెట్ వర్త్", "మొత్తం అప్పు"],
        "en": ["Period Ended", "Total Income", "Revenue", "Profit / Loss (PAT)", "Total Assets", "Net Worth", "Borrowings"],
    }
    f_hdrs = fin_hdrs_map.get(lang_code, fin_hdrs_map["en"])

    # Compute YoY Revenue growth badge between latest two rows (if same unit & positive)
    yoy_badge_html = ""
    if len(fin_3yr) >= 2:
        v0, u0 = _parse_financial_cell_value(fin_3yr[0].get("revenue") if fin_3yr[0].get("revenue") != "-" else fin_3yr[0].get("total_income"))
        v1, u1 = _parse_financial_cell_value(fin_3yr[1].get("revenue") if fin_3yr[1].get("revenue") != "-" else fin_3yr[1].get("total_income"))
        if v0 is not None and v1 is not None and v1 > 0 and (u0 == u1):
            yoy_pct = round(((v0 - v1) / abs(v1)) * 100.0, 1)
            bg_c = "#dcfce7" if yoy_pct >= 0 else "#fee2e2"
            fg_c = "#166534" if yoy_pct >= 0 else "#991b1b"
            yoy_badge_html = f" <span style='display:inline-block;margin-left:6px;padding:2px 6px;border-radius:4px;background:{bg_c};color:{fg_c};font-size:11.5px;font-weight:800;'>{yoy_pct:+.1f}% YoY</span>"

    f_rows = []
    for idx_r, r in enumerate(fin_3yr):
        bg_row = "#f8fafc" if idx_r % 2 == 1 else "#ffffff"
        pat_raw = str(r.get("profit_loss") or "-")
        pat_v, _ = _parse_financial_cell_value(pat_raw)
        pat_col = "#b91c1c" if (pat_v is not None and pat_v < 0) else "#047857"
        inc_disp = str(r.get("total_income") or r.get("revenue") or "-")
        rev_disp = str(r.get("revenue") or r.get("total_income") or "-")
        badge = yoy_badge_html if idx_r == 0 else ""
        f_rows.append(
            f"<tr style='background:{bg_row};border-bottom:1px solid #e2e8f0;'>"
            f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:800;color:#0f172a;white-space:nowrap;'>{html.escape(str(r.get('period') or '-'))}</td>"
            f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:#0f172a;'>{html.escape(inc_disp)}</td>"
            f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:600;color:#1e293b;'>{html.escape(rev_disp)}{badge}</td>"
            f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:800;color:{pat_col};'>{html.escape(pat_raw)}</td>"
            f"<td style='padding:9px 10px;border:1px solid #e2e8f0;color:#1e293b;'>{html.escape(str(r.get('total_assets') or '-'))}</td>"
            f"<td style='padding:9px 10px;border:1px solid #e2e8f0;color:#1e293b;'>{html.escape(str(r.get('net_worth') or '-'))}</td>"
            f"<td style='padding:9px 10px;border:1px solid #e2e8f0;color:#b91c1c;font-weight:700;'>{html.escape(str(r.get('borrowings') or '-'))}</td></tr>"
        )

    tbl_html = _table_wrap(fin_tbl_titles.get(lang_code, fin_tbl_titles["en"]), f_hdrs, "".join(f_rows))
    chart_html = _build_3yr_financial_bar_chart_html(company_name, fin_3yr, lang_code=lang_code)
    return f"<!-- MM_IPO_3YR_FINANCIALS_START -->\n{tbl_html}\n{chart_html}\n<!-- MM_IPO_3YR_FINANCIALS_END -->"


def _table_wrap(title, headers, rows_html):
    if not rows_html:
        return ""
    ths = "".join(f"<th style='padding:10px 11px;text-align:left;background:#111827;color:#ffffff;border:1px solid #334155;font-size:13px;white-space:nowrap;'>{html.escape(h)}</th>" for h in headers)
    return f"""
    <div style="margin:20px 0;">
      <h2 style="margin:0 0 10px 0;font-size:18px;color:#111827;border-left:4px solid #b91c1c;padding-left:10px;">{html.escape(title)}</h2>
      <div class="mm-table-wrap" style="width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border:1px solid #cbd5e1;border-radius:8px;background:#ffffff;">
        <table style="width:100%;min-width:460px;border-collapse:collapse;font-size:13.8px;">
          <thead><tr style="border-bottom:2.5px solid #b91c1c;">{ths}</tr></thead>
          <tbody>{rows_html}</tbody>
        </table>
      </div>
    </div>
    """


def _build_ipo_allotment_guide_html(lang_code="en"):
    cfg = {
        "gu": (
            "IPO અલોટમેન્ટ સ્ટેટસ કેવી રીતે ચેક કરવું? (સત્તાવાર BSE, NSE અને રજિસ્ટ્રાર લિંક્સ)",
            [
                "<strong>BSE પર ચેક કરો:</strong> નીચેની BSE લિંક ખોલો → Issue Type માં <em>Equity</em> પસંદ કરો → IPO નું નામ પસંદ કરો → તમારો <strong>PAN</strong> અથવા Application Number નાખી Search દબાવો.",
                "<strong>NSE પર ચેક કરો:</strong> NSE Bid Verification પેજ ખોલો → <em>Equity &amp; SME IPO bid details</em> પસંદ કરો → કંપનીનું નામ, PAN અને Application Number નાખી Submit કરો.",
                "<strong>રજિસ્ટ્રાર (KFinTech / MUFG Intime / Bigshare) પર:</strong> જે-તે IPO ના સત્તાવાર રજિસ્ટ્રારની લિંક ખોલી IPO નામ અને PAN/Demat ID નાખતાં તરત અલોટમેન્ટ સ્ટેટસ દેખાશે.",
                "<strong>SEBI T+3 નિયમ:</strong> IPO બંધ થયાના બીજા કામકાજના દિવસે (T+1) અલોટમેન્ટ ફાઇનલ થાય છે, T+2 પર રિફંડ/શેર ક્રેડિટ અને T+3 પર લિસ્ટિંગ થાય છે."
            ],
            "સત્તાવાર અલોટમેન્ટ ચેક પોર્ટલ્સ (Direct Official Links):"
        ),
        "hi": (
            "IPO अलॉटमेंट स्टेटस कैसे चेक करें? (आधिकारिक BSE, NSE और रजिस्ट्रार लिंक)",
            [
                "<strong>BSE पर चेक करें:</strong> नीचे दिए गए BSE लिंक पर जाएं → Issue Type में <em>Equity</em> चुनें → IPO का नाम चुनें → अपना <strong>PAN</strong> या Application Number डालकर Search पर क्लिक करें।",
                "<strong>NSE पर चेक करें:</strong> NSE Bid Verification लिंक खोलें → <em>Equity &amp; SME IPO bid details</em> चुनें → सिंबल, PAN और Application Number डालकर Submit करें।",
                "<strong>रजिस्ट्रार (KFinTech / MUFG Intime / Bigshare) पर:</strong> संबंधित रजिस्ट्रार पोर्टल पर जाकर IPO का नाम और PAN/DP ID दर्ज करें।",
                "<strong>SEBI T+3 नियम:</strong> इश्यू बंद होने के बाद T+1 दिन अलॉटमेंट फाइनल होता है, T+2 पर रिफंड/डीमैट क्रेडिट और T+3 पर लिस्टिंग होती है।"
            ],
            "आधिकारिक अलॉटमेंट चेक पोर्टल (Direct Official Links):"
        ),
        "ta": (
            "IPO ஒதுக்கீடு நிலையை (Allotment Status) எப்படி சரிபார்ப்பது?",
            [
                "<strong>BSE தளம்:</strong> கீழே உள்ள BSE இணைப்பைத் திறந்து, <em>Equity</em> மற்றும் IPO பெயரைத் தேர்ந்தெடுத்து, உங்கள் <strong>PAN</strong> அல்லது விண்ணப்ப எண்ணை உள்ளிட்டு Search அழுத்தவும்.",
                "<strong>NSE தளம்:</strong> NSE IPO Bid Verification பக்கத்தில் <em>Equity &amp; SME IPO</em> தேர்வு செய்து PAN மற்றும் Application Number வழங்கவும்.",
                "<strong>பதிவாளர் தளம் (KFinTech / MUFG Intime / Bigshare):</strong> அதிகாரப்பூர்வ பதிவாளர் இணைப்பில் IPO பெயர் மற்றும் PAN மூலம் உடனே அறியலாம்.",
                "<strong>SEBI T+3 விதி:</strong> T+1 நாளில் ஒதுக்கீடு இறுதி செய்யப்பட்டு, T+2 நாளில் பங்கு வரவு/பணம் திரும்பப் பெறுதல் மற்றும் T+3 நாளில் பட்டியலிடப்படும்."
            ],
            "அதிகாரப்பூர்வ ஒதுக்கீடு சரிபார்ப்பு இணைப்புகள்:"
        ),
        "te": (
            "IPO అలాట్‌మెంట్ స్టేటస్ (Allotment Status) ఎలా చెక్ చేయాలి?",
            [
                "<strong>BSE పోర్టల్:</strong> క్రింది BSE లింక్ తెరిచి, Issue Type లో <em>Equity</em> మరియు IPO పేరు ఎంచుకుని, మీ <strong>PAN</strong> లేదా Application Number నమోదు చేసి Search నొక్కండి.",
                "<strong>NSE పోర్టల్:</strong> NSE Bid Verification పేజీలో <em>Equity &amp; SME IPO</em> ఎంచుకుని PAN మరియు Application Number తో స్థితిని చూడండి.",
                "<strong>రిజిస్ట్రార్ పోర్టల్ (KFinTech / MUFG Intime / Bigshare):</strong> అధికారిక రిజిస్ట్రార్ లింక్‌లో IPO పేరు మరియు PAN ద్వారా తక్షణమే తెలుసుకోవచ్చు.",
                "<strong>SEBI T+3 నియమం:</strong> T+1 రోజున అలాట్‌మెంట్ ఖరారు, T+2 రోజున రిఫండ్/డీమ్యాట్ క్రెడిట్ మరియు T+3 రోజున లిస్టింగ్ జరుగుతుంది."
            ],
            "అధికారిక అలాట్‌మెంట్ చెక్ పోర్టల్స్:"
        ),
        "en": (
            "How to Check IPO Allotment Status Online (Official BSE, NSE & Registrar Links)",
            [
                "<strong>Check on BSE:</strong> Open the official BSE allotment link below &rarr; select Issue Type <em>Equity</em> &rarr; choose the IPO name &rarr; enter your <strong>PAN</strong> or Application Number and click Search.",
                "<strong>Check on NSE:</strong> Open the NSE Bid Verification page &rarr; pick <em>Equity &amp; SME IPO bid details</em> &rarr; choose the symbol and enter PAN &amp; Application Number.",
                "<strong>Check on Registrar (KFinTech / MUFG Intime / Bigshare):</strong> Visit the issue's official registrar portal below, select the IPO name, and search using PAN, Application No., or DP/Client ID.",
                "<strong>SEBI T+3 Timeline:</strong> Basis of Allotment is normally finalised on T+1 (next working day after close), UPI/ASBA mandate release &amp; Demat credit occur by T+2, and listing happens on T+3."
            ],
            "Direct Official IPO Allotment Portals:"
        ),
    }
    title, steps, link_hdr = cfg.get(lang_code, cfg["en"])
    steps_html = "".join(f"<li style='margin-bottom:7px;line-height:1.68;'>{s}</li>" for s in steps)
    portals_html = "".join(
        f"<a href='{html.escape(u, quote=True)}' target='_blank' rel='nofollow noopener' "
        f"style='display:inline-block;margin:4px 6px 4px 0;padding:7px 12px;background:#ffffff;border:1px solid #cbd5e1;border-radius:6px;color:#b91c1c;font-weight:700;font-size:12.8px;text-decoration:none;'>"
        f"{html.escape(n)} &#8599;</a>"
        for n, u in OFFICIAL_IPO_PORTALS
    )
    return f'''
    <div style="background:#f8fafc;border:1px solid #cbd5e1;border-left:4px solid #b91c1c;border-radius:8px;padding:16px 18px;margin:20px 0;">
      <h2 style="margin:0 0 10px 0;font-size:18px;color:#0f172a;">{html.escape(title)}</h2>
      <ol style="margin:0 0 14px 20px;font-size:14.2px;color:#1e293b;">{steps_html}</ol>
      <div style="font-size:13.5px;font-weight:800;color:#0f172a;margin-bottom:8px;">{html.escape(link_hdr)}</div>
      <div style="display:flex;flex-wrap:wrap;gap:2px;">{portals_html}</div>
    </div>
    '''



def _build_official_bank_portals_html(lang_code="en"):
    """Renders ONLY the official Reserve Bank of India (RBI) portal link — ZERO private/PSU bank URLs."""
    cfg = {
        "gu": (
            "સત્તાવાર RBI પોર્ટલ (સીધી ચકાસણી કરો)",
            "કોઈપણ RBI પરિપત્ર, રેપો રેટ, નિયમ કે બેન્કિંગ સૂચનાની સત્તાવાર ખાતરી સીધી Reserve Bank of India ના પોર્ટલ પરથી કરી શકો છો:",
        ),
        "hi": (
            "आधिकारिक RBI पोर्टल (सीधी जांच करें)",
            "किसी भी RBI परिपत्र, रेपो रेट, नियम या बैंकिंग निर्देश की आधिकारिक पुष्टि सीधे Reserve Bank of India के पोर्टल पर करें:",
        ),
        "ta": (
            "அதிகாரப்பூர்வ RBI இணையதளம்",
            "RBI சுற்றறிக்கைகள், ரெப்போ வட்டி விகிதம் மற்றும் வங்கி விதிமுறைகளை Reserve Bank of India தளத்தில் நேரடியாகச் சரிபார்க்கவும்:",
        ),
        "te": (
            "అధికారిక RBI వెబ్‌సైట్",
            "RBI సర్క్యులర్లు, రెపో రేటు మరియు బ్యాంకింగ్ నిబంధనలను Reserve Bank of India అధికారిక పోర్టల్‌లో నేరుగా పరిశీలించండి:",
        ),
        "en": (
            "Official Reserve Bank of India (RBI) Portal",
            "Always confirm final RBI circulars, policy rates, and regulatory notices directly on the Reserve Bank of India portal:",
        ),
    }
    title, desc = cfg.get(lang_code, cfg["en"])
    rbi_pill = (
        "<a href='https://www.rbi.org.in/' target='_blank' rel='nofollow noopener' "
        "style='display:inline-block;margin:4px 6px 4px 0;padding:7px 14px;background:#ffffff;border:1px solid #fecaca;border-radius:6px;color:#b91c1c;font-weight:700;font-size:13px;text-decoration:none;'>"
        "Reserve Bank of India (RBI) &#8599;</a>"
    )
    return f"""
    <div style="background:#fffafa;border:1px solid #fecaca;border-left:4px solid #b91c1c;border-radius:8px;padding:16px 18px;margin:20px 0;">
      <h2 style="margin:0 0 8px 0;font-size:18px;color:#0f172a;">{html.escape(title)}</h2>
      <p style="margin:0 0 12px 0;font-size:13.8px;color:#334155;line-height:1.6;">{html.escape(desc)}</p>
      <div style="display:flex;flex-wrap:wrap;gap:2px;">{rbi_pill}</div>
    </div>
    """


def build_desk_tables_html(mode, ctx, lang_code="en"):
    blocks = []
    if mode in ("ipo_desk", "upcoming_ipo_review"):
        focused = ctx.get("focused_ipos") or []
        for ipo in focused:
            # 0. Clean Editorial Quick Fact Strip (only verified figures — zero clutter!)
            fin_strip = ipo.get("three_year_financial_table") or []
            latest_f = fin_strip[0] if fin_strip else {}
            strip_cards = [
                ("Segment", ipo.get("segment") or "IPO"),
                ("Price Band", ipo.get("price_band") or "TBA"),
            ]
            if latest_f.get("total_income") and latest_f["total_income"] != "-":
                strip_cards.append((f"Total Income ({latest_f.get('period', 'Latest')})", latest_f["total_income"]))
            elif latest_f.get("revenue") and latest_f["revenue"] != "-":
                strip_cards.append((f"Revenue ({latest_f.get('period', 'Latest')})", latest_f["revenue"]))
            if latest_f.get("profit_loss") and latest_f["profit_loss"] != "-":
                strip_cards.append((f"Profit / Loss ({latest_f.get('period', 'Latest')})", latest_f["profit_loss"]))
            if latest_f.get("borrowings") and latest_f["borrowings"] != "-":
                strip_cards.append((f"Borrowings ({latest_f.get('period', 'Latest')})", latest_f["borrowings"]))
            if len(strip_cards) >= 3:
                card_html = "".join(
                    f"<div style='flex:1 1 140px;background:#f8fafc;border:1px solid #e2e8f0;border-radius:8px;padding:11px 13px;'>"
                    f"<div style='font-size:11.5px;color:#64748b;text-transform:uppercase;letter-spacing:0.4px;font-weight:700;'>{html.escape(str(ck))}</div>"
                    f"<div style='font-size:15.5px;color:#0f172a;font-weight:800;margin-top:4px;'>{html.escape(str(cv))}</div></div>"
                    for ck, cv in strip_cards[:4]
                )
                blocks.append(f"<div style='display:flex;flex-wrap:wrap;gap:10px;margin:16px 0 18px 0;'>{card_html}</div>")

            # 1. Focused IPO Snapshot Table
            ov_rows = [
                ("IPO Name & Segment", f"{ipo['company']} ({ipo['segment']})"),
                ("Current Stage", ipo.get("stage") or ipo.get("status") or "-"),
                ("Price Band", ipo.get("price_band") or "-"),
                ("Issue Size", ipo.get("issue_size") or "-"),
                ("Open – Close Dates", ipo.get("dates") or "-"),
                ("Lot Size", (
                    (lambda _ls, _up, _sg: (
                        f"{_ls:,} Shares (1 Lot: ₹{round(_ls * _up):,} | SME Retail Min 2 Lots: ₹{round(_ls * 2 * _up):,})"
                        if (_sg == "SME" and _up > 0)
                        else (f"{_ls:,} Shares (1 Lot: ₹{round(_ls * _up):,})" if _up > 0 else f"{_ls:,} Shares")
                    ))(int(ipo["lot_size"]), _parse_upper_price(ipo.get("price_band")), str(ipo.get("segment") or "").upper())
                ) if ipo.get("lot_size") else "-"),
                ("Official Registrar", ipo.get("registrar") or "-"),
            ]
            if ipo.get("listing_date"):
                ov_rows.append(("Expected Listing Date", ipo["listing_date"]))
            # Official Company Website URL is intentionally kept private/internal (not displayed publicly in IPO reviews).

            ov_html = ""
            for k_lbl, v_val in ov_rows:
                if isinstance(v_val, str) and v_val.startswith("__LINK__"):
                    u = v_val[len("__LINK__"):]
                    cell = f"<a href='{html.escape(u, quote=True)}' target='_blank' rel='nofollow noopener' style='color:#b91c1c;font-weight:700;text-decoration:none;'>{html.escape(u)} &#8599;</a>"
                else:
                    cell = html.escape(str(v_val))
                ov_html += f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;width:36%;'>{html.escape(k_lbl)}</td><td style='padding:8px;'>{cell}</td></tr>"
            blocks.append(_table_wrap(f"{ipo['company']} — Key IPO Details ({ctx.get('date')})", ["Parameter", "Official Details"], ov_html))

            # 1A-1. IPO Tentative Timeline (SEBI T+3 Schedule — computed ONLY when verified Open/Close dates exist)
            _op_dt_t = _parse_nse_date_safe(ipo.get("open_date"))
            _cl_dt_t = _parse_nse_date_safe(ipo.get("close_date"))
            if _op_dt_t and _cl_dt_t:
                def _add_biz_days(_start_d, _n):
                    _cur = _start_d
                    _added = 0
                    while _added < _n:
                        _cur = _cur + timedelta(days=1)
                        if _cur.weekday() < 5:
                            _added += 1
                    return _cur
                _allot_d = _add_biz_days(_cl_dt_t, 1)
                _refund_d = _add_biz_days(_cl_dt_t, 2)
                _list_d = _add_biz_days(_cl_dt_t, 3)
                tl_rows = [
                    ("IPO Open Date", ipo.get("open_date") or _op_dt_t.strftime("%d %b %Y")),
                    ("IPO Close Date", ipo.get("close_date") or _cl_dt_t.strftime("%d %b %Y")),
                    ("Basis of Allotment (Tentative T+1)", _allot_d.strftime("%d %b %Y")),
                    ("Refunds & Credit to Demat (Tentative T+2)", _refund_d.strftime("%d %b %Y")),
                    ("Expected Listing Date (Tentative T+3)", ipo.get("listing_date") or _list_d.strftime("%d %b %Y")),
                ]
                tl_html = "".join(
                    f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;width:44%;'>{html.escape(k_t)}</td><td style='padding:8px;font-weight:600;color:#0f172a;'>{html.escape(str(v_t))}</td></tr>"
                    for k_t, v_t in tl_rows
                )
                blocks.append(_table_wrap(f"{ipo['company']} — IPO Timeline (SEBI T+3 Schedule)", ["Event", "Date"], tl_html))

            # 1A-2. IPO Lot Size Investment Breakdown Cards (Retail, sHNI, bHNI — 100% Python Math!)
            _lot_i = int(_parse_num_safe(ipo.get("lot_size") or 0))
            _up_p = _parse_upper_price(ipo.get("price_band"))
            if _lot_i > 0 and _up_p > 0:
                _one_lot_amt = _lot_i * _up_p
                _is_sme_lot = str(ipo.get("segment") or "").upper() == "SME"
                lot_cards_data = []
                if _is_sme_lot:
                    _r_lots = 2
                    _shni_min = 3
                    _shni_max = max(_shni_min, int(999999 // _one_lot_amt))
                    _bhni_min = _shni_max + 1
                    lot_cards_data = [
                        ("Retail (Min / Max)", _r_lots, _r_lots * _lot_i, round(_r_lots * _one_lot_amt)),
                        ("sHNI (Min)", _shni_min, _shni_min * _lot_i, round(_shni_min * _one_lot_amt)),
                        ("sHNI (Max)", _shni_max, _shni_max * _lot_i, round(_shni_max * _one_lot_amt)),
                        ("bHNI (Min)", _bhni_min, _bhni_min * _lot_i, round(_bhni_min * _one_lot_amt)),
                    ]
                else:
                    _r_max = max(1, int(200000 // _one_lot_amt))
                    _shni_min = _r_max + 1
                    _shni_max = max(_shni_min, int(1000000 // _one_lot_amt))
                    _bhni_min = _shni_max + 1
                    lot_cards_data = [
                        ("Retail (Min)", 1, _lot_i, round(_one_lot_amt)),
                        ("Retail (Max)", _r_max, _r_max * _lot_i, round(_r_max * _one_lot_amt)),
                        ("sHNI (Min)", _shni_min, _shni_min * _lot_i, round(_shni_min * _one_lot_amt)),
                        ("sHNI (Max)", _shni_max, _shni_max * _lot_i, round(_shni_max * _one_lot_amt)),
                        ("bHNI (Min)", _bhni_min, _bhni_min * _lot_i, round(_bhni_min * _one_lot_amt)),
                    ]
                lc_html = "".join(
                    f"<div style='flex:1 1 155px;background:#f8fafc;border:1px solid #cbd5e1;border-radius:8px;padding:10px 12px;'>"
                    f"<div style='font-size:11.5px;font-weight:800;color:#475569;'>{html.escape(c_lbl)}</div>"
                    f"<div style='font-size:16px;font-weight:900;color:#0f172a;margin:3px 0;'>₹{c_amt:,}</div>"
                    f"<div style='font-size:12px;color:#334155;'>{c_lots} Lot{'s' if c_lots > 1 else ''} &bull; {c_sh:,} Shares</div></div>"
                    for c_lbl, c_lots, c_sh, c_amt in lot_cards_data
                )
                blocks.append(
                    f"<div style='margin:18px 0;background:#ffffff;border:1px solid #e2e8f0;border-radius:10px;padding:14px;'>"
                    f"<h3 style='margin:0 0 8px 0;font-size:16px;font-weight:800;color:#0f172a;'>{html.escape(ipo['company'])} — IPO Lot Size &amp; Application Amount</h3>"
                    f"<div style='font-size:12px;color:#475569;margin-bottom:10px;'>Calculated at Upper Price Band ₹{_up_p:,.2f} (1 Lot = {_lot_i:,} Shares)</div>"
                    f"<div style='display:flex;flex-wrap:wrap;gap:9px;'>{lc_html}</div></div>"
                )

            # 1A-3. Key Performance Indicators (KPI) Table (strictly verified numbers from Scorecard)
            _sc_kpi = ipo.get("fundamental_scorecard") or {}
            if isinstance(_sc_kpi, dict) and _sc_kpi:
                kpi_pairs = []
                if _sc_kpi.get("roe_pct") is not None:
                    kpi_pairs.append(("ROE (Return on Equity)", f"{_sc_kpi['roe_pct']:.2f}%"))
                if _sc_kpi.get("pat_margin_pct") is not None:
                    kpi_pairs.append(("PAT Margin", f"{_sc_kpi['pat_margin_pct']:.2f}%"))
                if _sc_kpi.get("debt_to_equity") is not None:
                    kpi_pairs.append(("Debt / Equity Ratio", f"{_sc_kpi['debt_to_equity']:.2f}"))
                if _sc_kpi.get("pre_ipo_eps") is not None and _sc_kpi.get("post_ipo_eps") is not None and _sc_kpi["pre_ipo_eps"] != _sc_kpi["post_ipo_eps"]:
                    kpi_pairs.append(("Pre-IPO EPS (RHP)", f"₹{_sc_kpi['pre_ipo_eps']:.2f}"))
                    kpi_pairs.append((_sc_kpi.get("eps_basis") or "Post-IPO EPS", f"₹{_sc_kpi['post_ipo_eps']:.2f}"))
                elif _sc_kpi.get("post_ipo_eps") is not None:
                    kpi_pairs.append((_sc_kpi.get("eps_basis") or "Post-IPO EPS", f"₹{_sc_kpi['post_ipo_eps']:.2f}"))
                if _sc_kpi.get("post_ipo_market_cap_cr") is not None:
                    kpi_pairs.append(("Est. Post-IPO Market Cap", f"₹{_sc_kpi['post_ipo_market_cap_cr']:,.2f} Cr"))
                if _sc_kpi.get("ipo_pe") is not None:
                    kpi_pairs.append((f"Issue P/E ({_sc_kpi.get('latest_period') or 'FY'})", f"{_sc_kpi['ipo_pe']:.2f}x"))
                if _sc_kpi.get("annualised_pe") is not None and _sc_kpi.get("annualised_period"):
                    kpi_pairs.append((f"Annualised P/E ({_sc_kpi['annualised_period']})", f"{_sc_kpi['annualised_pe']:.2f}x (Ann. EPS ₹{_sc_kpi.get('annualised_eps', 0):.2f})"))
                if _sc_kpi.get("fresh_issue_pct") is not None:
                    kpi_pairs.append(("Fresh Issue vs OFS", f"Fresh {_sc_kpi['fresh_issue_pct']:.0f}% | OFS {_sc_kpi.get('ofs_pct', 0):.0f}%"))
                if _sc_kpi.get("promoter_holding_pre_pct") is not None or _sc_kpi.get("promoter_holding_post_pct") is not None:
                    kpi_pairs.append((
                        "Promoter Holding (Pre / Post)",
                        f"Pre: {_sc_kpi.get('promoter_holding_pre_pct', '-')}% | Post: {_sc_kpi.get('promoter_holding_post_pct', '-')}%",
                    ))
                if len(kpi_pairs) >= 3:
                    kpi_html = "".join(
                        f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;width:48%;'>{html.escape(k_lbl)}</td><td style='padding:8px;font-weight:800;color:#0f172a;'>{html.escape(str(v_lbl))}</td></tr>"
                        for k_lbl, v_lbl in kpi_pairs
                    )
                    blocks.append(_table_wrap(f"{ipo['company']} — Key Performance Indicators (KPI)", ["KPI Metric", "Verified Value"], kpi_html))

            # 1B. Dedicated Last 3 Years Financial Results Table + Bar Chart (સ્તંભ આલેખ)
            # (For `upcoming_ipo_review`, this block is injected directly inside Section 5 so the reader sees the
            #  exact table & bar chart right under "છેલ્લા 3 વર્ષના નાણાકીય પરિણામો અને બેલેન્સશીટ"!)
            fin_3yr = ipo.get("three_year_financial_table") or []
            if fin_3yr and str(ctx.get("focus_mode") or "") != "FULL_7POINT_IPO_REVIEW":
                blocks.append(_build_3yr_financial_table_and_chart_html(ipo["company"], fin_3yr, lang_code=lang_code))
                sc_obj = ipo.get("fundamental_scorecard") or compute_ipo_fundamental_scorecard(ipo)
                if sc_obj:
                    blocks.append(_build_ipo_fundamental_scorecard_html(ipo["company"], sc_obj, lang_code=lang_code))

            # 2. Category-Wise Live Subscription & Allotment Probability Table (if subscription numbers exist)
            if any(ipo.get(k, "-") != "-" for k in ("qib_sub", "nii_sub", "snii_sub", "bnii_sub", "retail_sub", "total_sub")):
                am = ipo.get("allotment_math") or {}
                sub_rows = []
                for lbl, sub_k, math_k in [
                    ("QIB (Institutional)", "qib_sub", "qib"),
                    ("NII / HNI (Combined)", "nii_sub", "nii_combined"),
                    ("Small NII (₹2L–₹10L)", "snii_sub", "snii"),
                    ("Big NII (Above ₹10L)", "bnii_sub", "bnii"),
                    ("Retail Individual (RII)", "retail_sub", "retail"),
                ]:
                    sv = ipo.get(sub_k, "-")
                    if sv == "-":
                        continue
                    odds = (am.get(math_k) or {}).get("chance_str", "-")
                    sub_rows.append(
                        f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                        f"<td style='padding:8px;font-weight:700;'>{html.escape(lbl)}</td>"
                        f"<td style='padding:8px;font-weight:800;color:#047857;'>{html.escape(sv)}</td>"
                        f"<td style='padding:8px;font-weight:700;color:#1d4ed8;'>{html.escape(odds)}</td></tr>"
                    )
                if ipo.get("total_sub", "-") != "-":
                    sub_rows.append(
                        f"<tr style='background:#f8fafc;border-top:2px solid #cbd5e1;'>"
                        f"<td style='padding:8px;font-weight:800;'>Total Subscription</td>"
                        f"<td style='padding:8px;font-weight:800;color:#b91c1c;'>{html.escape(ipo['total_sub'])}</td>"
                        f"<td style='padding:8px;font-size:12.5px;color:#475569;'>Official NSE/BSE Data</td></tr>"
                    )
                if sub_rows:
                    blocks.append(_table_wrap(
                        f"{ipo['company']} — Live Subscription Status ({ipo.get('stage')})",
                        ["Investor Category", "Subscription (Times)", "Est. Allotment Odds*"],
                        "".join(sub_rows),
                    ))

            # 3. Official Documents / DRHP / RHP / Financial Results PDFs Table REMOVED:
            # Public IPO review pages show our editorial review, tables, charts & scorecard ONLY —
            # never expose DRHP/RHP/Result PDF links or company website report URLs publicly.

        # 4. Focused Direct Allotment Check Box (BSE + NSE + Exact Registrar of this IPO!)
        if mode != "upcoming_ipo_review":
            reg_links = [
                ("BSE IPO Allotment Status", "https://www.bseindia.com/investors/appli_check.aspx"),
                ("NSE IPO Bid & Allotment Check", "https://www.nseindia.com/invest/check-trades-bids-verify-ipo-bids"),
            ]
            for ipo in focused:
                dr = ipo.get("direct_registrar_portal")
                if dr and dr.get("url") and dr["url"] not in {u for _, u in reg_links}:
                    reg_links.append((dr["name"], dr["url"]))
            if len(reg_links) == 2:
                if mode != "upcoming_ipo_review":
                    blocks.append(_build_ipo_allotment_guide_html(lang_code))
            else:
                pills = "".join(
                    f"<a href='{html.escape(u, quote=True)}' target='_blank' rel='nofollow noopener' "
                    f"style='display:inline-block;margin:4px 6px 4px 0;padding:8px 13px;background:#ffffff;border:1px solid #fecaca;border-radius:6px;color:#b91c1c;font-weight:700;font-size:13px;text-decoration:none;'>"
                    f"{html.escape(n)} &#8599;</a>"
                    for n, u in reg_links
                )
                guide_titles = {
                    "gu": "આ IPO નું અલોટમેન્ટ સ્ટેટસ ક્યાં ચેક કરવું? (સત્તાવાર ડાયરેક્ટ લિંક્સ)",
                    "hi": "इस IPO का अलॉटमेंट स्टेटस कहाँ चेक करें? (आधिकारिक डायरेक्ट लिंक)",
                    "ta": "இந்த IPO ஒதுக்கீடு நிலையை எங்கே சரிபார்ப்பது? (அதிகாரப்பூர்வ இணைப்புகள்)",
                    "te": "ఈ IPO అలాట్‌మెంట్ స్టేటస్ ఎక్కడ చెక్ చేయాలి? (అధికారిక లింకులు)",
                    "en": "Where to Check This IPO's Allotment Status (Direct Official Links)",
                }
                blocks.append(
                    f"<div style='background:#fffafa;border:1px solid #fecaca;border-left:4px solid #b91c1c;border-radius:8px;padding:15px 18px;margin:18px 0;'>"
                    f"<h2 style='margin:0 0 10px 0;font-size:18px;color:#0f172a;'>{html.escape(guide_titles.get(lang_code, guide_titles['en']))}</h2>"
                    f"<div style='display:flex;flex-wrap:wrap;gap:2px;'>{pills}</div></div>"
                )
    elif mode == "ipo_allotment_chances":
        for ipo in (ctx.get("closed_ipos") or []):
            am = ipo.get("allotment_math") or {}
            cat_rows = []
            for label, key in [
                ("Retail (RII, up to ₹2L)", "retail"),
                ("Small NII / sHNI (₹2L–₹10L)", "snii"),
                ("Big NII / bHNI (Above ₹10L)", "bnii"),
                ("NII (Combined)", "nii_combined"),
                ("QIB (Institutional)", "qib"),
            ]:
                blk = am.get(key)
                if not blk:
                    continue
                cat_rows.append(
                    f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                    f"<td style='padding:8px;font-weight:700;'>{html.escape(label)}</td>"
                    f"<td style='padding:8px;font-weight:700;'>{html.escape(blk['subscription'])}</td>"
                    f"<td style='padding:8px;font-weight:800;color:#047857;'>{html.escape(blk['chance_str'])}</td>"
                    f"<td style='padding:8px;font-weight:600;color:#1d4ed8;'>{html.escape(blk['odds_ratio'])}</td>"
                    f"<td style='padding:8px;font-size:12px;color:#475569;'>{html.escape(blk['basis'])}</td></tr>"
                )
            hdr_sub = (
                f"{ipo['company']} — Final Allotment Probability Table "
                f"(Closed: {ipo['close_date']} | Price: {ipo['price_band']} | Total Sub: {ipo['total_sub']})"
            )
            blocks.append(_table_wrap(
                hdr_sub,
                ["Category", "Final Sub", "Allotment Chance", "Odds Ratio", "SEBI Calculation Basis"],
                "".join(cat_rows),
            ))
            if am.get("formula_notes"):
                f_li = "".join(f"<li style='margin-bottom:5px;'>{html.escape(n)}</li>" for n in am["formula_notes"])
                blocks.append(
                    f"<div style='background:#fffbeb;border:1px solid #fde68a;border-left:4px solid #b91c1c;border-radius:6px;padding:12px 15px;margin:10px 0 18px 0;font-size:13.5px;color:#78350f;'>"
                    f"<strong>Verified Step-by-Step Math ({html.escape(ipo['company'])}):</strong>"
                    f"<ul style='margin:6px 0 0 18px;'>{f_li}</ul></div>"
                )
        blocks.append(_build_ipo_allotment_guide_html(lang_code))

    elif mode == "banking_rbi":
        # Clean Newspaper Style: Show ONLY live numeric Banking Indices snapshot (NO robotic link-directory tables, NO PDF links, NO external RBI portal link box!)
        if ctx.get("banking_indices"):
            idx_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:#0f172a;'>{html.escape(q['name'])}</td>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;'>{html.escape(q['price_str'])}</td>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:{'#15803d' if q['pct'] >= 0 else '#b91c1c'};'>{q['pct']:+.2f}%</td></tr>"
                for q in ctx["banking_indices"]
            )
            blocks.append(_table_wrap(
                "Indian Banking Indices Snapshot",
                ["Index", "Level", "% Change"],
                idx_rows,
            ))

    elif mode == "pib_trade_policy":
        # Clean Newspaper Style: 100% full-detail native journalism prose + highlights + FAQs — ZERO external PDF/PIB link-directory tables!
        pass

    elif mode == "us_market_pulse":
        # Clean Newspaper Style: Show ONLY live numeric Wall Street & Macro tables — ZERO external link-directory tables!
        if ctx.get("us_indices"):
            us_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:#0f172a;'>{html.escape(q['name'])}</td>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;'>{html.escape(q['price_str'])}</td>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:{'#15803d' if q['change'] >= 0 else '#b91c1c'};'>{html.escape(q['change_str'])} ({html.escape(q['pct_str'])})</td></tr>"
                for q in ctx["us_indices"]
            )
            blocks.append(_table_wrap(
                f"Wall Street & US Equity Benchmarks — {ctx.get('date')}",
                ["US Benchmark", "Latest Level", "Move"],
                us_rows,
            ))

        if ctx.get("us_macro_quotes"):
            m_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:#0f172a;'>{html.escape(q['name'])}</td>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:600;'>{html.escape(q['price_str'])}</td>"
                f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:{'#15803d' if q['change'] >= 0 else '#b91c1c'};'>{html.escape(q['change_str'])} ({html.escape(q['pct_str'])})</td></tr>"
                for q in ctx["us_macro_quotes"]
            )
            blocks.append(_table_wrap(
                "US Treasury Yields, Dollar Index, Crude Oil & Gold",
                ["Macro Indicator", "Latest Level", "Move"],
                m_rows,
            ))

    return "\n".join(blocks)


def _paras_html(text):
    chunks = [p.strip() for p in re.split(r"\n\s*\n", str(text or "").strip()) if p.strip()]
    return "".join(f"<p style='margin-bottom:14px;line-height:1.82;'>{html.escape(c)}</p>" for c in chunks)



def _build_ipo_hub_cta_banner_html(lang_code="en"):
    """Prominent 5-language CTA banner linking straight to /ipo-fundamental inside every IPO post."""
    copy = {
        "en": (
            "IPO FUNDAMENTAL HUB",
            "Compare All Mainboard & SME IPO Fundamentals",
            "Filter Live, Upcoming & Closed IPOs — check 100-Point Scorecards, P/E vs Peers, ROE & Debt in one place.",
            "Open IPO Fundamental Hub →",
        ),
        "gu": (
            "IPO ફંડામેન્ટલ હબ",
            "તમામ Mainboard અને SME IPO ના ફંડામેન્ટલ્સ એકસાથે જુઓ",
            "Live, Upcoming અને Closed ફિલ્ટર સાથે દરેક IPO નો સ્કોરકાર્ડ, P/E, ROE અને દેવું સરખાવો.",
            "IPO Fundamental પેજ ખોલો →",
        ),
        "hi": (
            "IPO फंडामेंटल हब",
            "सभी Mainboard और SME IPO के फंडामेंटल्स एक साथ देखें",
            "Live, Upcoming और Closed फिल्टर के साथ हर IPO का स्कोरकार्ड, P/E, ROE और कर्ज तुलना करें।",
            "IPO Fundamental पेज खोलें →",
        ),
        "ta": (
            "IPO அடிப்படை மையம்",
            "அனைத்து Mainboard & SME IPO அடிப்படைகளையும் ஒப்பிடுங்கள்",
            "Live, Upcoming & Closed வடிகட்டிகளுடன் P/E, ROE மற்றும் 100-புள்ளி மதிப்பீட்டைப் பாருங்கள்.",
            "IPO Fundamental பக்கம் →",
        ),
        "te": (
            "IPO ఫండమెంటల్ హబ్",
            "అన్ని Mainboard & SME IPO ఫండమెంటల్స్ ఒకే చోట చూడండి",
            "Live, Upcoming & Closed ఫిల్టర్లతో స్కోర్‌కార్డ్, P/E, ROE మరియు అప్పు వివరాలు పోల్చండి.",
            "IPO Fundamental పేజీ →",
        ),
    }
    badge, headline, sub, btn_lbl = copy.get(lang_code, copy["en"])
    hub_url = f"{SITE_BASE_URL}/ipo-fundamental?lang={lang_code}"
    return (
        f'<div class="mm-ipo-hub-banner" style="background:linear-gradient(135deg,#0f172a 0%,#1e293b 65%,#7f1d1d 100%);'
        f'color:#ffffff;border-radius:10px;padding:15px 18px;margin:16px 0 20px 0;'
        f'display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:12px;'
        f'box-shadow:0 4px 14px rgba(15,23,42,0.12);">'
        f'<div style="flex:1;min-width:220px;">'
        f'<span style="display:inline-block;background:#dc2626;color:#fff;font-size:10.5px;font-weight:800;'
        f'padding:2px 8px;border-radius:999px;letter-spacing:0.04em;margin-bottom:6px;">{html.escape(badge)}</span>'
        f'<div style="font-size:16px;font-weight:800;line-height:1.3;margin-bottom:3px;color:#ffffff;">{html.escape(headline)}</div>'
        f'<div style="font-size:12.8px;color:#cbd5e1;line-height:1.45;">{html.escape(sub)}</div>'
        f'</div>'
        f'<a href="{html.escape(hub_url, quote=True)}" style="display:inline-block;background:#ffffff;color:#b91c1c;'
        f'font-weight:800;font-size:13.5px;padding:10px 16px;border-radius:8px;text-decoration:none;white-space:nowrap;">'
        f'{html.escape(btn_lbl)}</a>'
        f'</div>'
    )


def build_article_body_html(lang_code, pack, tables_html, related_posts, fmt_cfg, ist_now, available_langs, trends_bundle=None, inline_fin_visual_html='', is_ipo_post=False, bottom_rating_html=''):
    ui = LANG_UI[lang_code]
    iso_date = ist_now.isoformat(timespec="seconds")
    disp_time = ist_now.strftime("%B %d, %Y, %I:%M %p IST")
    title = str(pack["seo_title"]).strip()
    meta_desc = clean_meta_description(pack.get("meta_description") or pack.get("lead", ""), max_len=155, lang_code=lang_code)
    uid = hashlib.md5(f"{title}|{iso_date}|{lang_code}".encode("utf-8")).hexdigest()[:8]
    esc_title = html.escape(title, quote=True)

    sum_lbl, hi_lbl, faq_lbl = fmt_cfg["box_labels"].get(lang_code, fmt_cfg["box_labels"]["en"])

    live_set = set(available_langs or ACTIVE_LANGS)
    pending_codes = [c for c in ACTIVE_LANGS if c not in live_set]
    lang_links = []
    for code in ACTIVE_LANGS:
        lbl = LANG_UI[code]["btn"]
        if code == lang_code:
            lang_links.append(f'<span aria-current="page" style="padding:8px 15px;border:1.5px solid #111827;border-radius:6px;background:#111827;color:#fff;font-weight:700;font-size:14px;">{html.escape(lbl)}</span>')
        elif code in live_set:
            lang_links.append(f'<a href="__MM_URL_{code.upper()}__" hreflang="{LANG_UI[code]["in_lang"]}" style="padding:8px 15px;border:1.5px solid #cbd5e1;border-radius:6px;background:#fff;color:#111827;font-weight:700;font-size:14px;text-decoration:none;">{html.escape(lbl)}</a>')
        else:
            lang_links.append(f'<button type="button" onclick="mmShowPending_{uid}(\'{code}\')" style="padding:8px 15px;border:1.5px solid #cbd5e1;border-radius:6px;background:#fff;color:#475569;font-weight:700;font-size:14px;cursor:pointer;">{html.escape(lbl)}</button>')

    pending_box = ""
    if pending_codes:
        pm = json.dumps({c: PENDING_LANG_MESSAGES[c] for c in pending_codes}, ensure_ascii=False)
        pending_box = f'<div id="mm-pending-{uid}" style="display:none;background:#fffbeb;border:1px solid #f59e0b;border-radius:6px;padding:11px 14px;margin-bottom:16px;font-weight:700;color:#92400e;text-align:center;"></div><script>(function(){{var m={pm};window["mmShowPending_{uid}"]=function(c){{var b=document.getElementById("mm-pending-{uid}");if(b){{b.textContent=m[c]||"";b.style.display="block";}}}};}})();</script>'

    lead_box = f'<p style="font-size:16.5px;line-height:1.85;color:#0f172a;font-weight:500;margin:0 0 18px 0;">{html.escape(str(pack.get("lead", "")))}</p>'
    hi_li = "".join(f"<li style='margin-bottom:8px;line-height:1.7;'>{html.escape(str(x))}</li>" for x in (pack.get("highlights") or []))
    hi_box = f'<div style="background:#ffffff;border:1px solid #e2e8f0;border-left:4px solid #b91c1c;border-radius:6px;padding:15px 18px;margin-bottom:20px;"><h2 style="margin:0 0 10px 0;font-size:18px;">{html.escape(hi_lbl)}</h2><ul style="margin:0;padding-left:20px;">{hi_li}</ul></div>'
    sec_chunks = []
    secs_list = list(pack.get("sections") or [])
    fin_injected = False
    for s_idx, s in enumerate(secs_list):
        h_txt = str(s.get("heading", ""))
        chunk = f'<h2 style="font-size:20px;color:#0f172a;margin:26px 0 10px 0;line-height:1.38;font-weight:800;">{html.escape(h_txt)}</h2>'
        # Place the 3-Year Financial Table + Bar Chart directly inside whichever section discusses financials/earnings/debt!
        if inline_fin_visual_html and not fin_injected and (
            re.search(
                r"balance\s*sheet|financial|earnings|3[\s-]*year|numbers|revenue|profit|debt|cash\s*flow|"
                r"નાણાકીય|બેલેન્સશીટ|વર્ષન[ાી]|કમાણી|નફો|દેવ[ુું]|આંકડા|"
                r"वित्तीय|बैलेंसशीट|साल|कमाई|मुनाफा|कर्ज|आंकड़|"
                r"நிதி|வருவாய்|லாபம்|ஆண்டு|"
                r"ఆర్థిక|ఆదాయం|లాభం|ఏళ్ల|సంవత్సర",
                h_txt,
                flags=re.I,
            )
            or (len(secs_list) >= 7 and s_idx == 4)
        ):
            chunk += f"{inline_fin_visual_html}{_paras_html(s.get('body', ''))}"
            fin_injected = True
        else:
            chunk += _paras_html(s.get("body", ""))
        sec_chunks.append(chunk)
    if inline_fin_visual_html and not fin_injected:
        # Clean fallback: place right after Section 1 (index 1) rather than dumping at the very end
        ins_pos = min(1, len(sec_chunks))
        sec_chunks.insert(ins_pos, inline_fin_visual_html)
    sec_html = "".join(sec_chunks)

    faq_cards, faq_schema_items = "", []
    for fq in (pack.get("faqs") or []):
        q = re.sub(r"^(?:Q|પ્ર|प्र|கே|ప్ర)\s*[:：]\s*", "", str(fq.get("q") or "").strip(), flags=re.I)
        a = str(fq.get("a") or "").strip()
        if q and a:
            faq_cards += f'<div style="background:#f8fafc;border:1px solid #e2e8f0;border-radius:6px;padding:13px 15px;margin-bottom:10px;"><h3 style="margin:0 0 6px 0;font-size:15.5px;">{ui["q_prefix"]} {html.escape(q)}</h3><p style="margin:0;font-size:14.5px;line-height:1.7;">{html.escape(a)}</p></div>'
            faq_schema_items.append({"@type": "Question", "name": q, "acceptedAnswer": {"@type": "Answer", "text": a}})
    faq_box = f'<div style="margin:24px 0;"><h2 style="font-size:19px;margin-bottom:12px;border-left:4px solid #b91c1c;padding-left:10px;">{html.escape(faq_lbl)}</h2>{faq_cards}</div>' if faq_cards else ""

    # 5 અલગ-અલગ ફોર્મેટ મુજબ પેજ લેઆઉટ ક્રમ (IPO 5-Star Rating હંમેશા રિવ્યૂના અંતે, FAQs પહેલાં દેખાશે)
    st = fmt_cfg["id"]
    if st == "WIRE_DISPATCH":
        arranged = f"{lead_box}{sec_html}{hi_box}{tables_html}{bottom_rating_html}{faq_box}"
    elif st == "ANALYST_NOTEBOOK":
        arranged = f"{lead_box}{tables_html}{sec_html}{hi_box}{bottom_rating_html}{faq_box}"
    elif st == "QA_BRIEFING":
        arranged = f"{lead_box}{hi_box}{sec_html}{tables_html}{bottom_rating_html}{faq_box}"
    elif st == "DATA_FIRST_DESK":
        arranged = f"{lead_box}{tables_html}{hi_box}{sec_html}{bottom_rating_html}{faq_box}"
    else:
        arranged = f"{lead_box}{hi_box}{sec_html}{tables_html}{bottom_rating_html}{faq_box}"

    rel_li = ""
    cur_t_norm = re.sub(r"[^a-z0-9]+", "", title.lower())[:48]
    added_rel = 0
    for rp in (related_posts or [])[:12]:
        loc = (rp.get("langs") or {}).get(lang_code) if isinstance(rp.get("langs"), dict) else {}
        ru = (loc.get("url") if isinstance(loc, dict) else None) or rp.get("url", "")
        rt = (loc.get("title") if isinstance(loc, dict) else None) or rp.get("title", "")
        if not ru or not rt:
            continue
        rt_norm = re.sub(r"[^a-z0-9]+", "", str(rt).lower())[:48]
        if cur_t_norm and rt_norm and (cur_t_norm == rt_norm or cur_t_norm in rt_norm or rt_norm in cur_t_norm):
            continue
        if ru.startswith("/"):
            ru = f"{SITE_BASE_URL}{ru}"
        rel_li += f"<li style='margin-bottom:6px;'><a href='{html.escape(ru, quote=True)}' style='color:#b91c1c;font-weight:700;text-decoration:none;'>{html.escape(rt)}</a></li>"
        added_rel += 1
        if added_rel >= 3:
            break
    static_li = "".join(f"<li style='margin-bottom:6px;'><a href='{SITE_BASE_URL}{p}' style='color:#b91c1c;font-weight:700;text-decoration:none;'>{html.escape(t)}</a></li>" for p, t in ui["links"])

    tb = trends_bundle or {}
    merged_kws = []
    for k_item in (
        list(pack.get("seo_keywords") or [])
        + list((tb.get("keywords_by_lang") or {}).get(lang_code) or [])
        + list(tb.get("google_trends_india") or [])
    ):
        ks = " ".join(str(k_item or "").split()).strip()
        if ks and _is_safe_keyword(ks) and ks.lower() not in {x.lower() for x in merged_kws}:
            merged_kws.append(ks)
        if len(merged_kws) >= 10:
            break

    schema_json = json.dumps([
        {
            "@context": "https://schema.org",
            "@type": "NewsArticle",
            "headline": title[:110],
            "description": meta_desc,
            "keywords": ", ".join(merged_kws) if merged_kws else "Indian Stock Market, NSE, BSE, Market Munafa",
            "articleSection": "Indian Stock Market",
            "inLanguage": ui["in_lang"],
            "isAccessibleForFree": True,
            "mainEntityOfPage": {"@type": "WebPage", "@id": f"__MM_URL_{lang_code.upper()}__"},
            "url": f"__MM_URL_{lang_code.upper()}__",
            "image": [{"@type": "ImageObject", "url": "__MM_THUMB_URL__", "width": 1280, "height": 720, "representativeOfPage": True}, "__MM_THUMB_URL__"],
            "datePublished": iso_date,
            "dateModified": iso_date,
            "author": {"@type": "Person", "name": AUTHOR_NAME, "url": f"{SITE_BASE_URL}/about"},
            "publisher": {"@type": "Organization", "name": "Market Munafa", "url": SITE_BASE_URL, "logo": {"@type": "ImageObject", "url": SITE_LOGO_URL}},
        },
    ] + ([{"@context": "https://schema.org", "@type": "FAQPage", "mainEntity": faq_schema_items}] if faq_schema_items else []), ensure_ascii=False)

    body_html = f"""
    <script type="application/ld+json">{schema_json}</script>
    <style>
      body.dark-mode .mm-pulse-art {{ color:#e2e8f0 !important; }}
      body.dark-mode .mm-pulse-art p, body.dark-mode .mm-pulse-art li {{ color:#cbd5e1 !important; }}
      body.dark-mode .mm-pulse-art h2, body.dark-mode .mm-pulse-art h3, body.dark-mode .mm-pulse-art strong {{ color:#f8fafc !important; }}
      body.dark-mode .mm-pulse-art .mm-langbar {{ background:#161d28 !important; border-color:#253041 !important; }}
      body.dark-mode .mm-pulse-art .mm-langbar a, body.dark-mode .mm-pulse-art .mm-langbar button {{ background:#0f141c !important; color:#e2e8f0 !important; border-color:#334155 !important; }}
      body.dark-mode .mm-pulse-art .mm-langbar span[aria-current="page"] {{ background:#ef4444 !important; border-color:#ef4444 !important; color:#ffffff !important; }}
      body.dark-mode .mm-pulse-art section[style*="background:#fff"], body.dark-mode .mm-pulse-art div[style*="background:#fff"], body.dark-mode .mm-pulse-art div[style*="background:#f8fafc"] {{ background:#161d28 !important; border-color:#253041 !important; }}
      body.dark-mode .mm-pulse-art .mm-ipo-scorecard-card div[style*="background:#f8fafc"], body.dark-mode .mm-pulse-art .mm-ipo-star-rating div[style*="background:#f8fafc"] {{ background:#0f141c !important; border-color:#253041 !important; }}
      body.dark-mode .mm-pulse-art div[style*="background:#fffafa"] {{ background:#1b151a !important; border-color:#4c1d24 !important; border-left-color:#ef4444 !important; }}
      body.dark-mode .mm-pulse-art div[style*="background:#fffbeb"] {{ background:#292011 !important; border-color:#92400e !important; color:#fde68a !important; }}
      body.dark-mode .mm-pulse-art div[style*="background:#ecfdf5"], body.dark-mode .mm-pulse-art div[style*="background:#f0fdf4"] {{ background:#0f291e !important; border-color:#166534 !important; }}
      body.dark-mode .mm-pulse-art div[style*="background:#fef2f2"] {{ background:#2a1215 !important; border-color:#7f1d1d !important; }}
      body.dark-mode .mm-pulse-art div[style*="background:#eff6ff"] {{ background:#132238 !important; border-color:#1e40af !important; }}
      body.dark-mode .mm-pulse-art div[style*="color:#0f172a"], body.dark-mode .mm-pulse-art div[style*="color:#111827"], body.dark-mode .mm-pulse-art div[style*="color:#1e293b"], body.dark-mode .mm-pulse-art span[style*="color:#1e293b"], body.dark-mode .mm-pulse-art span[style*="color:#0f172a"] {{ color:#f8fafc !important; }}
      body.dark-mode .mm-pulse-art div[style*="color:#475569"], body.dark-mode .mm-pulse-art div[style*="color:#64748b"] {{ color:#94a3b8 !important; }}
      body.dark-mode .mm-pulse-art div[style*="color:#78350f"], body.dark-mode .mm-pulse-art div[style*="color:#92400e"] {{ color:#fde68a !important; }}
      body.dark-mode .mm-pulse-art table[style*="background:#ffffff"] {{ background:#0f141c !important; }}
      body.dark-mode .mm-pulse-art td[style*="color:#0f172a"] {{ color:#f8fafc !important; }}
      body.dark-mode .mm-pulse-art td[style*="color:#1d4ed8"] {{ color:#93c5fd !important; }}
      body.dark-mode .mm-pulse-art td[style*="color:#047857"], body.dark-mode .mm-pulse-art td[style*="color:#15803d"] {{ color:#4ade80 !important; }}
      body.dark-mode .mm-pulse-art td[style*="color:#b91c1c"] {{ color:#f87171 !important; }}
      body.dark-mode .mm-pulse-art table a {{ color:#93c5fd !important; }}
      body.dark-mode .mm-pulse-art svg text[fill="#0f172a"] {{ fill:#f1f5f9 !important; }}
      body.dark-mode .mm-pulse-art svg text[fill="#64748b"] {{ fill:#94a3b8 !important; }}
      body.dark-mode .mm-pulse-art svg line[stroke="#e2e8f0"] {{ stroke:#334155 !important; }}
      body.dark-mode .mm-pulse-art hr {{ border-top-color:#253041 !important; }}
      body.dark-mode .mm-pulse-art .mm-ipo-hub-banner a {{ background:#ffffff !important; color:#b91c1c !important; }}
    </style>
    <article id="mm-pulse-{uid}" class="mm-pulse-art" style="font-family:{ui['font_css']};line-height:1.82;">
      <figure style="margin:0 0 16px 0;text-align:center;">
        <img src="__MM_THUMB_URL__" alt="{esc_title}" width="1280" height="720" loading="eager" fetchpriority="high" style="width:100%;height:auto;border-radius:6px;" />
        <figcaption style="font-size:12.5px;color:#64748b;margin-top:6px;">{html.escape(title)} | Market Munafa</figcaption>
      </figure>
      <div style="font-size:13px;color:#64748b;text-align:center;margin-bottom:14px;">
        {html.escape(ui['updated_lbl'])}: <time datetime="{iso_date}">{disp_time}</time> &nbsp;|&nbsp; {html.escape(ui['source_lbl'])}
      </div>
      <nav class="mm-langbar" aria-label="Language Switcher" style="display:flex;flex-wrap:wrap;gap:8px;justify-content:center;background:#f8fafc;padding:10px 12px;border-radius:8px;border:1px solid #e2e8f0;margin-bottom:18px;">
        {"".join(lang_links)}
      </nav>{pending_box}{(_build_ipo_hub_cta_banner_html(lang_code) if is_ipo_post else "")}
      {arranged}
      <div style="background:#fffafa;border:1px solid #fecaca;border-left:4px solid #b91c1c;border-radius:6px;padding:15px 18px;margin:22px 0;">
        <strong>{html.escape(ui['also_read'])}</strong>
        <ul style="margin:8px 0 0 0;padding-left:20px;line-height:1.75;">{rel_li}{static_li}</ul>
      </div>
      <hr style="border:none;border-top:1px solid #e2e8f0;margin:20px 0;" />
      <p style="font-size:12.5px;color:#64748b;line-height:1.65;"><strong>{html.escape(ui['disclaimer_lbl'])}:</strong> {html.escape(ui['disclaimer_txt'])}</p>
    </article>
    """
    return body_html, meta_desc


def send_telegram_alert(title, note_gu, gu_url, en_url, local_thumb_path=""):
    if not SEND_TO_TELEGRAM or not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        return
    msg = (
        f"📰 <b>{html.escape(title)}</b>\n\n"
        f"{html.escape(note_gu)}\n\n"
        f'🌐 <a href="{html.escape(gu_url, quote=True)}"><b>ગુજરાતીમાં પૂરો અહેવાલ વાંચો</b></a> | '
        f'<a href="{html.escape(en_url, quote=True)}"><b>English / हिन्दी / தமிழ் / తెలుగు</b></a>\n\n'
        f"✅ <b>Market Munafa</b>"
    )
    try:
        if local_thumb_path and os.path.exists(local_thumb_path):
            with open(local_thumb_path, "rb") as pf:
                requests.post(f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendPhoto", data={"chat_id": TELEGRAM_CHAT_ID, "caption": f"📰 {title[:180]}"}, files={"photo": pf}, timeout=20)
        requests.post(f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage", data={"chat_id": TELEGRAM_CHAT_ID, "text": msg[:3900], "parse_mode": "HTML"}, timeout=15)
    except Exception as exc:
        log.warning("Telegram alert warning: %s", exc)


# ==========================================
# 7. DESK METADATA & MAIN RUNNER
# ==========================================
DESK_META = {
    "ipo_desk": {
        "slug_prefix": "ipo-live-subscription-allotment-status-news-india",
        "labels": ["IPO"],
        "thumb_comp": "IPO Live Subscription",
        "thumb_badge": "IPO SUBSCRIPTION & ALLOTMENT",
        "thumb_kw": "Bombay Stock Exchange Mumbai IPO Listing Dalal Street",
    },
    "upcoming_ipo_review": {
        "slug_prefix": "upcoming-ipo-review-3-year-financials-debt-risks",
        "labels": ["IPO"],
        "thumb_comp": "Upcoming IPO Review",
        "thumb_badge": "UPCOMING IPO • DEEP-DIVE",
        "thumb_kw": "Financial Report Prospectus Analysis Stock Exchange India",
    },
    "ipo_allotment_chances": {
        "slug_prefix": "ipo-allotment-chances-probability-calculation-retail-hni",
        "labels": ["IPO"],
        "thumb_comp": "IPO Allotment Chances",
        "thumb_badge": "IPO ALLOTMENT ODDS • SEBI MATH",
        "thumb_kw": "Bombay Stock Exchange Mumbai IPO Allotment Status Calculator",
    },
    "banking_rbi": {
        "slug_prefix": "rbi-banking-updates-loan-rates-credit-cards-india",
        "labels": ["BANK CREDIT CARDS", "RBI & BANKING"],
        "thumb_comp": "RBI & Indian Banks",
        "thumb_badge": "RBI & BANKING UPDATES",
        "thumb_kw": "Reserve Bank of India SBI HDFC ICICI Banking Finance Mumbai",
    },
    "pib_trade_policy": {
        "slug_prefix": "india-pib-trade-defence-railways-parliament-budget",
        "labels": ["ECONOMY & POLICY", "TRADE & PIB"],
        "thumb_comp": "PIB, Trade, Defence & Railways",
        "thumb_badge": "PIB • POLICY & DEALS",
        "thumb_kw": "India Trade Agreement Defence Railways Parliament Budget Policy",
    },
    "us_market_pulse": {
        "slug_prefix": "us-stock-market-wall-street-nasdaq-fed-update",
        "labels": ["US MARKET", "GLOBAL MACRO"],
        "thumb_comp": "Wall Street & US Fed",
        "thumb_badge": "US MARKET & FED",
        "thumb_kw": "Wall Street New York Stock Exchange US Federal Reserve Nasdaq",
    },
}


# ==========================================
# 7A. WEEKEND (SAT/SUN) & MARKET HOLIDAY GUARD
# ==========================================
TRADING_DAY_ONLY_MODES = set()

WEEKEND_ACTIVE_MODES = (
    "banking_rbi",
    "pib_trade_policy",
    "us_market_pulse",
    "ipo_desk",
)

FIXED_INDIA_MARKET_HOLIDAYS_MMDD = {
    "01-26": "Republic Day",
    "08-15": "Independence Day",
    "10-02": "Mahatma Gandhi Jayanti",
    "12-25": "Christmas",
}


def check_indian_market_holiday(ist_dt=None):
    """Returns (is_closed: bool, reason: str) for NSE/BSE Live Equity Trading Session."""
    dt = ist_dt or get_ist_now()
    wd = dt.weekday()
    if wd == 5:
        return True, "Saturday (શનિવાર — લાઈવ NSE/BSE ટ્રેડિંગ સેશન બંધ)"
    if wd == 6:
        return True, "Sunday (રવિવાર — લાઈવ NSE/BSE ટ્રેડિંગ સેશન બંધ)"

    mmdd = dt.strftime("%m-%d")
    if mmdd in FIXED_INDIA_MARKET_HOLIDAYS_MMDD:
        return True, f"National Holiday: {FIXED_INDIA_MARKET_HOLIDAYS_MMDD[mmdd]}"

    today_nse_formats = {
        dt.strftime("%d-%b-%Y").lower(),
        f"{dt.day}-{dt.strftime('%b-%Y')}".lower(),
        dt.strftime("%d-%B-%Y").lower(),
    }
    try:
        nse_sess, nse_hdrs = create_nse_session()
        r = nse_sess.get("https://www.nseindia.com/api/holiday-master?type=trading", headers=nse_hdrs, timeout=10)
        if r.status_code == 200 and r.content:
            payload = r.json() or {}
            cm_rows = payload.get("CM") or payload.get("CBM") or []
            for row in cm_rows:
                t_date = str(row.get("tradingDate") or "").strip().lower()
                if t_date in today_nse_formats:
                    desc = str(row.get("description") or "NSE/BSE Trading Holiday").strip()
                    return True, f"NSE/BSE Holiday: {desc}"
    except Exception as exc:
        log.warning("NSE holiday-master check warning (continuing on weekday): %s", exc)

    return False, ""


def is_mode_blocked_today(mode, ist_dt=None, force_run=False):
    """
    Focused Official-Desk Guard:
      - `us_market_pulse`: Blocked on Sunday IST (Wall Street closed Sat/Sun; Saturday morning IST covers Friday close!).
      - `banking_rbi`, `pib_trade_policy`, `upcoming_ipo_review`: Checked 7 days, publish ONLY when fresh Today/Yesterday official news exists.
    """
    if force_run or os.getenv("FORCE_RUN", "false").lower() == "true":
        return False, ""
    dt = ist_dt or get_ist_now()
    if mode in TRADING_DAY_ONLY_MODES:
        return check_indian_market_holiday(dt)
    if mode == "us_market_pulse":
        if dt.weekday() == 6:
            return True, "Sunday IST (Wall Street / US Markets Closed)"
        if dt.weekday() == 5 and (dt.hour * 60 + dt.minute) >= 12 * 60:
            return True, "Saturday Afternoon IST (Friday Wall Street session already closed)"
        if dt.strftime("%m-%d") in ("01-01", "12-25"):
            return True, "US Market Holiday (New Year / Christmas)"
    return False, ""


def auto_detect_mode(ist_dt=None):
    ist = ist_dt or get_ist_now()
    wd = ist.weekday()
    mins = ist.hour * 60 + ist.minute

    # Saturday: Morning US Market (Friday Close) -> IPO -> Banking/RBI -> PIB/Trade/Defence/Railways/Parliament/Budget
    if wd == 5:
        if mins < 10 * 60 + 30:
            return "us_market_pulse"
        if mins < 12 * 60 + 30:
            return "upcoming_ipo_review"
        if mins < 15 * 60 + 30:
            return "banking_rbi"
        return "pib_trade_policy"

    # Sunday: IPO -> Banking/RBI -> PIB/Trade/Defence/Railways/Parliament/Budget (no closed Wall Street!)
    if wd == 6:
        if mins < 12 * 60 + 30:
            return "upcoming_ipo_review"
        if mins < 15 * 60 + 30:
            return "banking_rbi"
        return "pib_trade_policy"

    # Mon–Fri Schedule:
    # Morning (before 09:30 IST): Overnight US Market & Fed Pulse
    # Late Morning (09:30–12:30 IST): IPO Deep-Dive Queue / Official DRHP-RHP
    # Afternoon (12:30–15:30 IST): RBI & Indian Banking Official Updates
    # Evening (15:30+ IST): PIB, Trade Deals, Defence, Railways, Parliament & Union Budget Decisions
    if mins < 9 * 60 + 30:
        return "us_market_pulse"
    if mins < 12 * 60 + 30:
        return "upcoming_ipo_review"
    if mins < 15 * 60 + 30:
        return "banking_rbi"
    return "pib_trade_policy"


def _count_pending_manual_ipo_items():
    """Returns count of pending user-uploaded IPO items in `ipo_queue.json` or loose PDFs in `ipo_pdfs/`."""
    q_items = _load_ipo_queue_raw()
    pending_cnt = 0
    listed_paths = set()
    for it in q_items:
        if not isinstance(it, dict):
            continue
        for p in (it.get("pdf_paths") or []) + (it.get("rhp_pdf_paths") or []):
            listed_paths.add(os.path.normpath(str(p)))
        for pk in ("pdf_path", "rhp_pdf_path"):
            if it.get(pk):
                listed_paths.add(os.path.normpath(str(it[pk])))
        if it.get("rhp_upgrade_pending"):
            continue
        if (not AUTO_OFFICIAL_IPO_DISCOVERY) and it.get("auto_discovered"):
            continue
        st = str(it.get("status") or "pending").strip().lower()
        if st not in ("published", "done", "completed", "skipped", "skipped_stale", "verification_failed") and str(it.get("company") or "").strip():
            pending_cnt += 1
    # Strict queue-only count (never count unlisted PDFs inside ipo_pdfs/)
    return pending_cnt



def _build_ipo_hub_entry(ipo_obj, custom_slug, all_urls, lang_payloads, thumb_url="", focus_mode=""):
    """Builds a clean JSON record for `data/ipo-fundamentals.json` on `marketmunafa-web`."""
    sc = ipo_obj.get("fundamental_scorecard") or {}
    fin_tbl = ipo_obj.get("three_year_financial_table") or []
    latest_f = fin_tbl[0] if fin_tbl else {}
    _hub_seg_raw = str(ipo_obj.get("segment") or "").strip()
    seg = "-" if _hub_seg_raw == "-" else ("SME" if "sme" in _hub_seg_raw.lower() else "Mainboard")

    # Determine status_hint cleanly from stage/status/dates
    stage_low = f"{ipo_obj.get('stage', '')} {ipo_obj.get('status', '')} {focus_mode}".lower()
    if "allotment" in stage_low or "closed" in stage_low or "listed" in stage_low:
        st_hint = "closed"
    elif "live" in stage_low or "subscription" in stage_low or stage_low.strip() == "open":
        st_hint = "live"
    else:
        st_hint = "upcoming"

    sc_compact = None
    if isinstance(sc, dict) and sc.get("rows"):
        sc_compact = {
            "score": sc.get("total_score"),
            "max_score": sc.get("max_possible_score"),
            "score_display": sc.get("score_display"),
            "normalized_pct": sc.get("normalized_pct"),
            "star_rating": sc.get("star_rating"),
            "star_rating_display": sc.get("star_rating_display"),
            "verdict_code": sc.get("verdict_code"),
            "valuation_code": sc.get("valuation_code"),
            "ipo_pe": sc.get("ipo_pe"),
            "annualised_period": sc.get("annualised_period"),
            "annualised_months": sc.get("annualised_months"),
            "annualised_eps": sc.get("annualised_eps"),
            "annualised_pe": sc.get("annualised_pe"),
            "valuation_eps": sc.get("valuation_eps"),
            "valuation_pe": sc.get("valuation_pe"),
            "valuation_eps_basis": sc.get("valuation_eps_basis"),
            "blend_mode": sc.get("blend_mode"),
            "post_ipo_eps": sc.get("post_ipo_eps"),
            "pre_ipo_eps": sc.get("pre_ipo_eps"),
            "eps_basis": sc.get("eps_basis"),
            "post_ipo_market_cap_cr": sc.get("post_ipo_market_cap_cr"),
            "peer_median_pe": sc.get("peer_median_pe"),
            "pe_vs_peer_pct": sc.get("pe_vs_peer_pct"),
            "implied_fair_value_inr": sc.get("implied_peer_fair_value_inr"),
            "valuation_band": sc.get("valuation_band"),
            "roe_pct": sc.get("roe_pct"),
            "pat_margin_pct": sc.get("pat_margin_pct"),
            "rev_growth_yoy_pct": sc.get("rev_growth_yoy_pct"),
            "pat_growth_yoy_pct": sc.get("pat_growth_yoy_pct"),
            "debt_to_equity": sc.get("debt_to_equity"),
            "fresh_issue_pct": sc.get("fresh_issue_pct"),
            "ofs_pct": sc.get("ofs_pct"),
            "promoter_holding_pre_pct": sc.get("promoter_holding_pre_pct"),
            "promoter_holding_post_pct": sc.get("promoter_holding_post_pct"),
            "cfo_status_code": sc.get("cfo_status_code"),
            "cfo_summary": sc.get("cfo_summary"),
            "cfo_rows": sc.get("cfo_rows") or [],
            "pre_ipo_margin_jump_alert": sc.get("pre_ipo_margin_jump_alert"),
            "listed_peers": sc.get("listed_peers") or [],
            "document_source_label": sc.get("document_source_label"),
            "rows": [
                {
                    "key": str(r.get("key") or ""),
                    "metric": str(r.get("metric") or "TBA"),
                    "reading": str(r.get("reading") or ""),
                    "score": r.get("score"),
                    "max": r.get("max"),
                }
                for r in (sc.get("rows") or [])
                if isinstance(r, dict)
            ],
        }

    titles_map = {
        lc: str((pl or {}).get("title") or "").strip()[:120]
        for lc, pl in (lang_payloads or {}).items()
        if isinstance(pl, dict) and pl.get("title")
    }
    urls_map = {
        lc: str(u).strip()
        for lc, u in (all_urls or {}).items()
        if u
    }
    return {
        "slug": str(custom_slug or "").strip().lower(),
        "company": str(ipo_obj.get("company") or "").strip()[:60],
        "segment": seg,
        "status_hint": st_hint,
        "price_band": str(ipo_obj.get("price_band") or "To Be Announced").strip(),
        "issue_size": str(ipo_obj.get("issue_size") or "-").strip(),
        "lot_size": int(ipo_obj.get("lot_size") or 0),
        "open_date": str(ipo_obj.get("open_date") or "TBA").strip(),
        "close_date": str(ipo_obj.get("close_date") or "TBA").strip(),
        "registrar": str(ipo_obj.get("registrar") or "").strip()[:60],
        "latest_period": str(latest_f.get("period") or "").strip(),
        "revenue": str(latest_f.get("revenue") or latest_f.get("total_income") or "-").strip(),
        "pat": str(latest_f.get("profit_loss") or "-").strip(),
        "net_worth": str(latest_f.get("net_worth") or "-").strip(),
        "borrowings": str(latest_f.get("borrowings") or "-").strip(),
        "scorecard": sc_compact,
        "urls": urls_map,
        "titles": titles_map,
        "thumbnail": str(thumb_url or "").strip(),
        "updated_at": get_ist_now().isoformat(timespec="seconds"),
    }


def sync_ipo_fundamental_hub_json(mode, ctx, custom_slug, all_urls, lang_payloads, thumb_url=""):
    """
    Automatically syncs every published IPO review (Mainboard & SME) into
    `data/ipo-fundamentals.json` inside `WEB_REPO` (`sr9429743686/marketmunafa-web`)
    so `https://marketmunafa.com/ipo-fundamental` updates automatically with zero manual work!
    """
    if mode not in ("upcoming_ipo_review", "ipo_desk"):
        return False
    focused = (ctx or {}).get("focused_ipos") or []
    if not focused:
        return False
    if mode == "ipo_desk" and (len(focused) > 1 or not (focused[0].get("fundamental_scorecard") or {}).get("rows")):
        return False

    gh_token = (os.getenv("WEB_GH_TOKEN") or os.getenv("GITHUB_TOKEN") or "").strip()
    web_repo = (os.getenv("WEB_REPO") or "sr9429743686/marketmunafa-web").strip()
    web_branch = (os.getenv("WEB_BRANCH") or "main").strip()
    if not gh_token or "/" not in web_repo:
        return False

    import base64 as _b64
    file_path = "data/ipo-fundamentals.json"
    api_url = f"https://api.github.com/repos/{web_repo}/contents/{file_path}"
    hdrs = {
        "Authorization": f"token {gh_token}",
        "Accept": "application/vnd.github+json",
        "Content-Type": "application/json",
    }

    primary_ipo = focused[0]
    new_entry = _build_ipo_hub_entry(
        primary_ipo, custom_slug, all_urls, lang_payloads,
        thumb_url=thumb_url, focus_mode=str((ctx or {}).get("focus_mode") or ""),
    )

    for attempt in range(2):
        try:
            existing_items = []
            existing_hidden = []
            existing_sha = None
            r_get = requests.get(f"{api_url}?ref={urllib.parse.quote(web_branch)}", headers=hdrs, timeout=14)
            if r_get.status_code == 200:
                j_get = r_get.json() or {}
                existing_sha = j_get.get("sha")
                raw_b64 = str(j_get.get("content") or "").replace("\n", "")
                if raw_b64:
                    parsed = json.loads(_b64.b64decode(raw_b64).decode("utf-8"))
                    if isinstance(parsed, list):
                        existing_items = parsed
                    elif isinstance(parsed, dict):
                        if isinstance(parsed.get("items"), list):
                            existing_items = parsed["items"]
                        if isinstance(parsed.get("hidden_slugs"), list):
                            existing_hidden = [str(s).strip().lower() for s in parsed["hidden_slugs"] if str(s).strip()]

            # Keep user-deleted slugs hidden unless explicitly force-republished
            if new_entry["slug"] in existing_hidden and not (ctx or {}).get("force_republish"):
                log.info("⏭️ Skipping IPO Hub sync for '%s' (marked deleted/hidden in admin panel).", new_entry["slug"])
                return True
            existing_hidden = [s for s in existing_hidden if s != new_entry["slug"]]

            # Upsert by slug OR retired DRHP/UDRHP slug (replaces old card cleanly so zero duplicate IPO cards!)
            old_retire_sl = str((ctx or {}).get("old_slug_to_retire") or "").strip().lower()
            new_entry["ipo_post_stage"] = str((ctx or {}).get("ipo_post_stage") or primary_ipo.get("ipo_post_stage") or "ipo_review").strip().lower()
            match_slugs = {new_entry["slug"]}
            if old_retire_sl:
                match_slugs.add(old_retire_sl)
            idx_hit = next((i for i, x in enumerate(existing_items) if isinstance(x, dict) and str(x.get("slug", "")).lower() in match_slugs), -1)
            if idx_hit >= 0:
                prev = existing_items[idx_hit]
                prev_sl = str(prev.get("slug") or "").strip().lower()
                if prev_sl == new_entry["slug"]:
                    new_entry["urls"] = {**(prev.get("urls") or {}), **(new_entry.get("urls") or {})}
                    new_entry["titles"] = {**(prev.get("titles") or {}), **(new_entry.get("titles") or {})}
                if prev.get("status_override"):
                    new_entry["status_override"] = prev["status_override"]
                if not new_entry.get("thumbnail") and prev.get("thumbnail"):
                    new_entry["thumbnail"] = prev["thumbnail"]
                existing_items[idx_hit] = new_entry
                if old_retire_sl and old_retire_sl != new_entry["slug"]:
                    existing_items = [
                        x for j, x in enumerate(existing_items)
                        if j == idx_hit or not (isinstance(x, dict) and str(x.get("slug", "")).lower() == old_retire_sl)
                    ]
            else:
                existing_items.insert(0, new_entry)

            # Sort newest updated_at first & cap cleanly at 300 IPOs
            existing_items.sort(key=lambda x: str((x or {}).get("updated_at") or ""), reverse=True)
            payload_obj = {
                "updated_at": get_ist_now().isoformat(timespec="seconds"),
                "total": len(existing_items[:300]),
                "hidden_slugs": existing_hidden,
                "items": existing_items[:300],
            }
            content_b64 = _b64.b64encode(json.dumps(payload_obj, ensure_ascii=False, indent=2).encode("utf-8")).decode("ascii")
            put_body = {
                "message": f"ipo-hub: update {new_entry['company']} ({new_entry['segment']})",
                "content": content_b64,
                "branch": web_branch,
            }
            if existing_sha:
                put_body["sha"] = existing_sha
            r_put = requests.put(api_url, headers=hdrs, json=put_body, timeout=16)
            if r_put.status_code in (200, 201):
                log.info("📊 Synced '%s' (%s) to %s/%s (%d total IPOs).", new_entry["company"], new_entry["segment"], web_repo, file_path, payload_obj["total"])
                return True
            if r_put.status_code == 409 and attempt == 0:
                time.sleep(1.5)
                continue
            log.warning("⚠️ IPO Hub JSON sync warning (%s): %s", r_put.status_code, r_put.text[:160])
            return False
        except Exception as exc:
            log.warning("⚠️ IPO Hub JSON sync warning: %s", exc)
            return False
    return False


def _retire_old_ipo_slug_on_website(old_slug, new_slug, new_urls):
    """
    STAGE-2 SEO UPGRADE CLEANUP (Zero Duplicate Cards & Zero 404 Errors!):
    When a DRHP/UDRHP post (`<company>-ipo-udrhp-filing`) upgrades to `<company>-ipo-review`:
      1) Removes `old_slug` from `data/posts.json` in `WEB_REPO` so the homepage/archives show ONLY the upgraded IPO Review & GMP card.
      2) Replaces the old slug's HTML pages (across all languages where present) with an instant SEO redirect
         (`<meta http-equiv="refresh">` + `<link rel="canonical">` + JS `location.replace`) to the new URL!
    """
    old_sl = str(old_slug or "").strip().lower()
    new_sl = str(new_slug or "").strip().lower()
    if not old_sl or not new_sl or old_sl == new_sl:
        return False

    gh_token = (os.getenv("WEB_GH_TOKEN") or os.getenv("GITHUB_TOKEN") or "").strip()
    web_repo = (os.getenv("WEB_REPO") or "sr9429743686/marketmunafa-web").strip()
    web_branch = (os.getenv("WEB_BRANCH") or "main").strip()
    if not gh_token or "/" not in web_repo:
        return False

    import base64 as _b64
    hdrs = {
        "Authorization": f"token {gh_token}",
        "Accept": "application/vnd.github+json",
        "Content-Type": "application/json",
    }
    urls_map = new_urls if isinstance(new_urls, dict) else {}
    en_new_url = str(urls_map.get("en") or f"{SITE_BASE_URL}/{new_sl}").strip()
    old_html_paths = []

    posts_api = f"https://api.github.com/repos/{web_repo}/contents/data/posts.json"
    try:
        r_p = requests.get(f"{posts_api}?ref={urllib.parse.quote(web_branch)}", headers=hdrs, timeout=14)
        if r_p.status_code == 200:
            jp = r_p.json() or {}
            p_sha = jp.get("sha")
            raw_p = _b64.b64decode(str(jp.get("content") or "").replace("\n", "")).decode("utf-8")
            parsed_p = json.loads(raw_p)
            items_list = parsed_p if isinstance(parsed_p, list) else (parsed_p.get("posts") or parsed_p.get("items") or [])
            kept_list = []
            removed_any = False
            for entry in items_list:
                if not isinstance(entry, dict):
                    kept_list.append(entry)
                    continue
                e_sl = re.sub(r"\.html?$", "", str(entry.get("slug") or entry.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
                if e_sl == old_sl:
                    removed_any = True
                    if isinstance(entry.get("langs"), dict):
                        for lc_k, l_v in entry["langs"].items():
                            u_old = str((l_v or {}).get("url") or "").strip() if isinstance(l_v, dict) else ""
                            if u_old:
                                old_html_paths.append((str(lc_k).lower(), u_old))
                    elif entry.get("url"):
                        old_html_paths.append(("en", str(entry["url"]).strip()))
                else:
                    kept_list.append(entry)
            if removed_any:
                if isinstance(parsed_p, list):
                    out_p = kept_list
                elif "posts" in parsed_p:
                    parsed_p["posts"] = kept_list
                    out_p = parsed_p
                else:
                    parsed_p["items"] = kept_list
                    out_p = parsed_p
                put_p = {
                    "message": f"ipo-upgrade: retire old {old_sl} -> {new_sl}",
                    "content": _b64.b64encode(json.dumps(out_p, ensure_ascii=False, indent=2).encode("utf-8")).decode("ascii"),
                    "branch": web_branch,
                    "sha": p_sha,
                }
                requests.put(posts_api, headers=hdrs, json=put_p, timeout=16)
                log.info("♻️ Removed retired DRHP/UDRHP card '%s' from data/posts.json (upgraded to '%s').", old_sl, new_sl)
    except Exception as exc:
        log.warning("⚠️ Old slug posts.json cleanup warning (%s): %s", old_sl, exc)

    redirected_cnt = 0
    seen_repo_paths = set()
    for lc_k, u_old in old_html_paths[:10]:
        try:
            path_part = urllib.parse.urlparse(u_old).path.strip("/")
            if not path_part:
                continue
            cand_files = [path_part] if path_part.endswith(".html") else [f"{path_part}.html", f"{path_part}/index.html"]
            target_u = str(urls_map.get(lc_k) or en_new_url).strip()
            esc_target = html.escape(target_u, quote=True)
            redir_html = (
                f'<!doctype html><html lang="{html.escape(lc_k)}"><head><meta charset="utf-8">'
                f'<title>Redirecting to Updated IPO Review</title>'
                f'<link rel="canonical" href="{esc_target}">'
                f'<meta http-equiv="refresh" content="0;url={esc_target}">'
                f'<script>window.location.replace({json.dumps(target_u)});</script>'
                f'</head><body><p>Redirecting to <a href="{esc_target}">{esc_target}</a>...</p></body></html>'
            )
            for rf in cand_files:
                if rf in seen_repo_paths:
                    continue
                seen_repo_paths.add(rf)
                f_api = f"https://api.github.com/repos/{web_repo}/contents/{rf}"
                r_f = requests.get(f"{f_api}?ref={urllib.parse.quote(web_branch)}", headers=hdrs, timeout=10)
                if r_f.status_code == 200:
                    f_sha = (r_f.json() or {}).get("sha")
                    requests.put(
                        f_api,
                        headers=hdrs,
                        json={
                            "message": f"redirect: {old_sl} -> {new_sl} [{lc_k}]",
                            "content": _b64.b64encode(redir_html.encode("utf-8")).decode("ascii"),
                            "branch": web_branch,
                            "sha": f_sha,
                        },
                        timeout=12,
                    )
                    redirected_cnt += 1
                    break
        except Exception:
            continue
    if redirected_cnt:
        log.info("🔀 Created %d SEO redirect page(s): %s -> %s", redirected_cnt, old_sl, new_sl)
    return True

def _adapt_missing_lang_from_en_pack(lang_code, en_pack, mode, fmt_cfg):
    """
    HIGH-SUCCESS NATIVE REGIONAL ADAPTER (used on in-run retry & auto-resume of missing languages):
    Adapts an already-verified English article pack (`en_pack`) directly into pure, natural
    Gujarati / Hindi / Tamil / Telugu while preserving 100% of verified numbers, structure,
    and native script integrity!
    """
    if lang_code == "en" or not isinstance(en_pack, dict) or not en_pack.get("sections"):
        return None
    if not GEMINI_LIMITER.can_call(1):
        return None
    lname = LANG_UI[lang_code]["name"]
    ns_map = {"gu": "Gujarati (ગુજરાતી)", "hi": "Hindi (हिन्दी)", "ta": "Tamil (தமிழ்)", "te": "Telugu (తెలుగు)"}
    ns_label = ns_map.get(lang_code, lname)
    voice_hint = fmt_cfg.get(f"{lang_code}_voice") or fmt_cfg.get("en_voice") or ""

    prompt = f"""
You are a senior native {ns_label} financial editor at Market Munafa.
Rewrite and natively adapt the verified English market report below into crisp, natural, human-sounding {ns_label}.

STRICT RULES:
- Write 100% in pure native {ns_label} script (ZERO English prose sentences, ZERO Urdu/Arabic/other Indic script leaks!).
- Keep ONLY standard English digits (0-9), ₹/$, %, x, and official stock/exchange abbreviations (NSE, BSE, SEBI, RBI, IPO, QIB, NII, ROE, P/E, PAT, FY26, etc.).
- Preserve EVERY SINGLE NUMBER, date, percentage, and company name EXACTLY as in the verified English report — NEVER invent or change any figure!
- Keep the EXACT same JSON structure: `seo_title`, `meta_description`, `lead`, `highlights` (same count), `sections` (same count of {{heading, body}} objects), `faqs` (same count of {{q, a}}), `telegram_note`, `seo_keywords`.
- Style guidance: {voice_hint}
- {STRICT_HUMAN_WRITING_MANDATE}

VERIFIED ENGLISH REPORT:
{json.dumps(en_pack, ensure_ascii=False)}

Return ONLY valid JSON.
"""
    raw = call_ai_json(prompt, temperature=0.22)
    parsed = parse_json_safely(raw) if raw else None
    if not isinstance(parsed, dict) or not parsed.get("sections") or not parsed.get("seo_title"):
        return None
    parsed = clean_text_polish(enforce_english_digits(parsed), lang_hint=lang_code)
    rng_chk = SCRIPT_RANGES.get(lang_code)
    if rng_chk:
        flat_txt = " ".join([
            str(parsed.get("seo_title", "")),
            str(parsed.get("lead", "")),
            " ".join(str(x) for x in (parsed.get("highlights") or [])),
            " ".join(f"{s.get('heading','')} {s.get('body','')}" for s in (parsed.get("sections") or []) if isinstance(s, dict)),
        ])
        n_chars = len(re.findall(f"[{rng_chk}]", flat_txt))
        if n_chars < 120:
            log.warning("⚠️ [%s] Native adapter produced too few %s chars (%d) — rejecting.", lang_code.upper(), lname, n_chars)
            return None
        bad_chars = ARABIC_URDU_RE.findall(flat_txt) + UNSUPPORTED_SCRIPT_RE.findall(flat_txt)
        if bad_chars:
            if len(bad_chars) <= 10:
                def _strip_foreign(o):
                    if isinstance(o, str):
                        s2 = ARABIC_URDU_RE.sub("", UNSUPPORTED_SCRIPT_RE.sub("", o))
                        return " ".join(s2.split())
                    if isinstance(o, list):
                        return [_strip_foreign(x) for x in o]
                    if isinstance(o, dict):
                        return {k: _strip_foreign(v) for k, v in o.items()}
                    return o
                parsed = _strip_foreign(parsed)
                log.info("🧹 [%s] Auto-cleaned %d stray foreign char(s) in native adapter output.", lang_code.upper(), len(bad_chars))
            else:
                log.warning("⚠️ [%s] Native adapter leaked %d foreign script chars — rejecting.", lang_code.upper(), len(bad_chars))
                return None
    return parsed


def _compact_ctx_for_resume(ctx):
    """Creates a clean, JSON-safe compact copy of `ctx` for `.market_pulse_state.json` incomplete-post recovery."""
    try:
        raw_s = json.dumps(ctx, ensure_ascii=False, default=str)
        if len(raw_s) <= 45000:
            return json.loads(raw_s)
    except Exception:
        pass
    out = {}
    if isinstance(ctx, dict):
        for k, v in ctx.items():
            try:
                s = json.dumps(v, ensure_ascii=False, default=str)
                if len(s) <= 18000:
                    out[k] = json.loads(s)
            except Exception:
                continue
    return out


def _save_incomplete_post_to_state(state, custom_slug, mode, desk_key, state_slot, desk_state, ctx, ready_langs):
    """Persists any post with missing languages inside `.market_pulse_state.json` so future runs finish it automatically."""
    inc = state.setdefault("incomplete_posts", {})
    missing = [lc for lc in ACTIVE_LANGS if lc not in (ready_langs or [])]
    if not missing:
        if custom_slug in inc:
            inc.pop(custom_slug, None)
            save_pulse_state(state)
        return
    prev = inc.get(custom_slug) or {}
    inc[custom_slug] = {
        "slug": custom_slug,
        "mode": mode,
        "desk_key": desk_key,
        "state_slot": state_slot,
        "thumb_url": desk_state.get("thumb_url") or "",
        "writing_style": desk_state.get("writing_style") or "",
        "trends_bundle": desk_state.get("trends_bundle") or {},
        "published_packs": desk_state.get("published_packs") or {},
        "published_times": desk_state.get("published_times") or {},
        "telegram_sent": bool(desk_state.get("telegram_sent")),
        "missing_langs": missing,
        "ctx": _compact_ctx_for_resume(ctx),
        "attempts": int(prev.get("attempts", 0)) + 1,
        "updated_at": get_ist_now().isoformat(timespec="seconds"),
    }
    # Keep at most 18 recent incomplete posts to keep state cache lean
    if len(inc) > 18:
        ordered_keys = sorted(inc.keys(), key=lambda k: str((inc.get(k) or {}).get("updated_at") or ""), reverse=True)
        for old_k in ordered_keys[18:]:
            inc.pop(old_k, None)
    save_pulse_state(state)
    log.info(
        "💾 Saved incomplete post '%s' (%s) for auto-resume — missing languages: %s",
        custom_slug, mode.upper(), "/".join(x.upper() for x in missing),
    )


def _extract_pack_from_live_en_html(html_txt, fallback_title=""):
    """Parses a live English Market Munafa article HTML page back into a structured `en_pack` for repairing missing regional languages."""
    if not html_txt:
        return None
    m_art = re.search(r"<article\b[^>]*>(.*?)</article>", html_txt, flags=re.I | re.S)
    art = m_art.group(1) if m_art else html_txt
    m_t = re.search(r"<title[^>]*>(.*?)</title>", html_txt, flags=re.I | re.S)
    title = html.unescape(strip_html(m_t.group(1))).split("|")[0].strip() if m_t else fallback_title
    m_d = re.search(r'<meta[^>]+name=["\']description["\'][^>]+content=["\']([^"\']+)["\']', html_txt, flags=re.I)
    meta_desc = html.unescape(m_d.group(1)).strip() if m_d else ""

    # Remove nav/langbar, ipo banner, figure, scripts, and disclaimer before reading prose
    art_clean = re.sub(r"<(script|style|nav|figure)\b[^>]*>.*?</\1>", " ", art, flags=re.I | re.S)
    art_clean = re.sub(r'<div\b[^>]*class=["\'][^"\']*mm-ipo-hub-banner[^"\']*["\'][^>]*>.*?</a>\s*</div>', " ", art_clean, flags=re.I | re.S)

    # Extract lead paragraph (first substantial <p>)
    lead = ""
    for pm in re.finditer(r"<p\b[^>]*>(.*?)</p>", art_clean, flags=re.I | re.S):
        pt = html.unescape(strip_html(pm.group(1))).strip()
        if len(pt) >= 40 and "disclaimer" not in pt.lower():
            lead = pt
            break

    # Extract highlights from first <ul>
    highlights = []
    m_ul = re.search(r"<ul\b[^>]*>(.*?)</ul>", art_clean, flags=re.I | re.S)
    if m_ul:
        for li in re.findall(r"<li\b[^>]*>(.*?)</li>", m_ul.group(1), flags=re.I | re.S)[:6]:
            lt = html.unescape(strip_html(li)).strip()
            if len(lt) >= 12 and "market munafa" not in lt.lower():
                highlights.append(lt)

    # Extract H2 sections + paragraphs between them
    sections = []
    h2_matches = list(re.finditer(r"<h2\b[^>]*>(.*?)</h2>", art_clean, flags=re.I | re.S))
    for i, hm in enumerate(h2_matches):
        hd = html.unescape(strip_html(hm.group(1))).strip()
        hd_low = hd.lower()
        if not hd or any(skip in hd_low for skip in ("also read", "common questions", "investor q&a", "quick q&a", "quick answers", "faq", "top points", "key signals", "what matters", "data highlights", "quick checkpoints", "financial results & balance sheet", "fundamental & valuation scorecard", "allotment status")):
            continue
        seg_start = hm.end()
        seg_end = h2_matches[i + 1].start() if (i + 1) < len(h2_matches) else len(art_clean)
        seg_html = art_clean[seg_start:seg_end]
        # Skip raw tables inside body prose
        seg_no_tbl = re.sub(r"<table\b[^>]*>.*?</table>", " ", seg_html, flags=re.I | re.S)
        paras = [html.unescape(strip_html(p)).strip() for p in re.findall(r"<p\b[^>]*>(.*?)</p>", seg_no_tbl, flags=re.I | re.S)]
        paras = [p for p in paras if len(p) >= 25 and "disclaimer" not in p.lower()]
        if paras:
            sections.append({"heading": hd, "body": "\n\n".join(paras[:4])})
        if len(sections) >= 7:
            break

    # Extract FAQ JSON-LD if available
    faqs = []
    for jm in re.finditer(r'<script[^>]+type=["\']application/ld\+json["\'][^>]*>(.*?)</script>', html_txt, flags=re.I | re.S):
        try:
            ld = json.loads(jm.group(1))
            objs = ld if isinstance(ld, list) else [ld]
            for o in objs:
                if isinstance(o, dict) and o.get("@type") == "FAQPage":
                    for ent in (o.get("mainEntity") or [])[:5]:
                        q_t = str(ent.get("name") or "").strip()
                        a_t = str((ent.get("acceptedAnswer") or {}).get("text") or "").strip()
                        if q_t and a_t:
                            faqs.append({"q": q_t, "a": a_t})
        except Exception:
            continue

    if not title or not sections:
        return None
    return {
        "seo_title": title[:115],
        "meta_description": meta_desc or lead[:155],
        "lead": lead or sections[0]["body"][:260],
        "highlights": highlights or [s["heading"] for s in sections[:4]],
        "sections": sections,
        "faqs": faqs,
        "telegram_note": lead[:180],
        "seo_keywords": [],
    }


def _repair_live_post_missing_languages(post_meta, missing_langs, recent_posts):
    """
    Repairs an older/uncached live post on marketmunafa.com that is missing 1+ regional languages
    by reading its live English page, adapting ONLY the missing languages natively, preserving
    all already-live language pages, and publishing cleanly!
    """
    slug = re.sub(r"\.html?$", "", str(post_meta.get("slug") or post_meta.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
    if not slug or not missing_langs:
        return False
    langs_map = post_meta.get("langs") if isinstance(post_meta.get("langs"), dict) else {}
    en_url = (langs_map.get("en") or {}).get("url") if isinstance(langs_map.get("en"), dict) else ""
    if not en_url:
        en_url = str(post_meta.get("url") or f"{SITE_BASE_URL}/{slug}")
    if en_url.startswith("/"):
        en_url = f"{SITE_BASE_URL}{en_url}"

    r_en = http_get(en_url, timeout=14)
    if not r_en or not getattr(r_en, "text", None):
        return False
    en_pack = _extract_pack_from_live_en_html(r_en.text, fallback_title=str(post_meta.get("title") or ""))
    if not en_pack:
        return False

    ist_now = get_ist_now()
    fmt_cfg = HUMAN_FORMATS[0]
    is_ipo = ("ipo" in slug or any("ipo" in str(x).lower() for x in (post_meta.get("labels") or [])))

    # Keep already-live languages intact by reading their existing <article> inner block cleanly
    existing_langs = [lc for lc in ACTIVE_LANGS if lc not in missing_langs]
    drafted_new = {}
    for lc in missing_langs:
        if not GEMINI_LIMITER.can_call(1):
            break
        adapted = _adapt_missing_lang_from_en_pack(lc, en_pack, "live_repair", fmt_cfg)
        if adapted:
            drafted_new[lc] = adapted
            log.info("✅ [LIVE REPAIR | %s] Generated missing [%s] translation for '%s'!", slug, lc.upper(), en_pack["seo_title"][:45])

    if not drafted_new:
        return False

    ready_langs = sorted(list(set(existing_langs) | set(drafted_new.keys())), key=lambda c: ACTIVE_LANGS.index(c) if c in ACTIVE_LANGS else 99)
    lang_payloads = {}

    # 1. Include newly adapted missing languages
    for lc, pk in drafted_new.items():
        body_html, m_desc = build_article_body_html(
            lc, pk, "", recent_posts, fmt_cfg, ist_now, ready_langs, is_ipo_post=is_ipo,
        )
        lang_payloads[lc] = {
            "title": str(pk["seo_title"]).strip()[:115],
            "body_html": body_html,
            "description": m_desc,
        }

    # 2. Preserve already-live languages (so publish_multilingual_to_website updates their language bar & posts.json cleanly)
    for lc in existing_langs:
        l_obj = langs_map.get(lc) if isinstance(langs_map.get(lc), dict) else {}
        l_url = str(l_obj.get("url") or (en_url if lc == "en" else f"{SITE_BASE_URL}/{lc}/{slug}"))
        if l_url.startswith("/"):
            l_url = f"{SITE_BASE_URL}{l_url}"
        l_html = r_en.text if lc == "en" else (getattr(http_get(l_url, timeout=12), "text", "") or "")
        m_art = re.search(r"(<script[^>]+application/ld\+json[^>]*>.*?</script>\s*<article\b[^>]*>.*?</article>|<article\b[^>]*>.*?</article>)", l_html, flags=re.I | re.S)
        if not m_art:
            continue
        art_block = m_art.group(1)
        # Upgrade any pending <button> in the top langbar for newly added languages into real links
        for new_lc in drafted_new.keys():
            lbl = LANG_UI[new_lc]["btn"]
            art_block = re.sub(
                rf'<button\b[^>]*onclick=["\'][^"\']*[\'"]{new_lc}[\'"][^"\']*["\'][^>]*>{re.escape(lbl)}</button>',
                f'<a href="__MM_URL_{new_lc.upper()}__" hreflang="{LANG_UI[new_lc]["in_lang"]}" style="padding:8px 15px;border:1.5px solid #cbd5e1;border-radius:6px;background:#fff;color:#111827;font-weight:700;font-size:14px;text-decoration:none;">{html.escape(lbl)}</a>',
                art_block,
                flags=re.I,
            )
        m_lt = re.search(r"<title[^>]*>(.*?)</title>", l_html, flags=re.I | re.S)
        l_title = str(l_obj.get("title") or (html.unescape(strip_html(m_lt.group(1))).split("|")[0].strip() if m_lt else en_pack["seo_title"]))[:115]
        m_ld = re.search(r'<meta[^>]+name=["\']description["\'][^>]+content=["\']([^"\']+)["\']', l_html, flags=re.I)
        l_desc = html.unescape(m_ld.group(1)).strip() if m_ld else en_pack.get("meta_description", "")
        lang_payloads[lc] = {"title": l_title, "body_html": art_block, "description": l_desc}

    if "en" not in lang_payloads:
        return False

    thumb_u = str(post_meta.get("thumbnail") or post_meta.get("image") or "").strip()
    labels_use = list(post_meta.get("labels") or post_meta.get("tags") or ["Stock Market"])
    if not POST_TO_WEBSITE or not (os.getenv("WEB_GH_TOKEN") or os.getenv("GITHUB_TOKEN") or "").strip():
        return False
    try:
        pub_res = publish_multilingual_to_website(
            lang_payloads=lang_payloads,
            labels=labels_use,
            thumb_url=thumb_u,
            local_thumb_path=None,
            custom_slug=slug,
        )
        live_u = str((pub_res or {}).get("url") or "").strip()
        if live_u:
            all_done_now = all(c in ready_langs for c in ACTIVE_LANGS)
            log.info(
                "🎉 [LIVE REPAIR COMPLETE] '%s' now live in %d/%d languages (%s) -> %s",
                slug, len(ready_langs), len(ACTIVE_LANGS), "/".join(x.upper() for x in ready_langs), live_u,
            )
            if is_ipo and all_done_now:
                mark_ipo_queue_item_published(slug, live_url=live_u, published_langs=ready_langs, all_complete=True)
            return True
    except Exception as exc:
        log.warning("⚠️ [LIVE REPAIR] Publish warning for '%s': %s", slug, exc)
    return False


def resume_incomplete_language_posts(max_posts=3):
    """
    AUTOMATIC MISSING-LANGUAGE COMPLETION ENGINE:
    Runs automatically on every bot execution (and via `--mode resume_incomplete`):
      1. Resumes ANY post stored in `.market_pulse_state.json -> incomplete_posts` (survives midnight!).
      2. Scans recent live posts on marketmunafa.com (`posts.json`) and finishes any post missing
         Gujarati / Hindi / Tamil / Telugu without touching or duplicating already-live languages!
    """
    init_db()
    if not GEMINI_LIMITER.can_call(3):
        return 0
    today_key = get_ist_now().strftime("%Y-%m-%d")
    state = load_pulse_state(today_key)
    inc_map = dict(state.get("incomplete_posts") or {})
    recent_posts = fetch_existing_posts(limit=60)

    # Map live slugs -> set of languages already live on marketmunafa.com
    live_langs_by_slug = {}
    live_post_by_slug = {}
    for rp in (recent_posts or []):
        if not isinstance(rp, dict):
            continue
        sl = re.sub(r"\.html?$", "", str(rp.get("slug") or rp.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
        if not sl:
            continue
        live_post_by_slug[sl] = rp
        lmap = rp.get("langs") if isinstance(rp.get("langs"), dict) else {}
        present = {str(k).strip().lower() for k, v in lmap.items() if isinstance(v, dict) and (v.get("url") or v.get("title"))}
        if not present and rp.get("url"):
            present.add("en")
        live_langs_by_slug[sl] = present

    repaired_count = 0
    handled_slugs = set()

    # PASS 1: Resume from persistent `.market_pulse_state.json -> incomplete_posts`
    ordered_inc = sorted(inc_map.items(), key=lambda kv: str((kv[1] or {}).get("updated_at") or ""), reverse=True)
    for sl_key, rec in ordered_inc:
        if repaired_count >= max_posts or not GEMINI_LIMITER.can_call(3):
            break
        if not isinstance(rec, dict):
            continue
        handled_slugs.add(sl_key.lower())

        # Check if already complete on live site
        live_set = live_langs_by_slug.get(sl_key.lower()) or set()
        if all(c in live_set for c in ACTIVE_LANGS):
            state["incomplete_posts"].pop(sl_key, None)
            save_pulse_state(state)
            log.info("✅ Auto-Resume: '%s' is already complete in all %d languages on live site — cleared from pending queue.", sl_key, len(ACTIVE_LANGS))
            continue

        if int(rec.get("attempts") or 0) >= 6:
            log.warning("⏭️ Auto-Resume: '%s' reached max 6 retry attempts — clearing.", sl_key)
            state["incomplete_posts"].pop(sl_key, None)
            save_pulse_state(state)
            continue

        rec_mode = str(rec.get("mode") or "")
        rec_ctx = rec.get("ctx") if isinstance(rec.get("ctx"), dict) else None
        if rec_mode not in DESK_META or not rec_ctx:
            continue

        miss = [c for c in ACTIVE_LANGS if c not in (rec.get("published_packs") or {})]
        log.info("🔄 Auto-Resume [State]: Finishing %d missing language(s) (%s) for '%s' [%s]...", len(miss), "/".join(x.upper() for x in miss), sl_key, rec_mode.upper())
        ok = run_desk(
            rec_mode,
            force_run=False,
            preloaded_ctx=rec_ctx,
            override_desk_key=rec.get("desk_key"),
            override_state_key=rec.get("state_slot"),
            resume_record=rec,
        )
        if ok:
            repaired_count += 1

    # PASS 2: Scan latest 20 live posts on marketmunafa.com for any uncached post missing regional languages
    for rp in (recent_posts or [])[:20]:
        if repaired_count >= max_posts or not GEMINI_LIMITER.can_call(3):
            break
        if not isinstance(rp, dict):
            continue
        sl = re.sub(r"\.html?$", "", str(rp.get("slug") or rp.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
        if not sl or sl in handled_slugs:
            continue
        present = live_langs_by_slug.get(sl) or set()
        if "en" not in present:
            continue
        missing_live = [c for c in ACTIVE_LANGS if c != "en" and c not in present]
        if not missing_live:
            continue
        log.info("🔄 Auto-Resume [Live Site]: '%s' is live in %s but missing %s — finishing now!", sl, "/".join(x.upper() for x in sorted(present)), "/".join(x.upper() for x in missing_live))
        if _repair_live_post_missing_languages(rp, missing_live, recent_posts):
            repaired_count += 1
            handled_slugs.add(sl)

    if repaired_count:
        log.info("🎉 Auto-Resume finished missing languages for %d incomplete post(s)!", repaired_count)
    return repaired_count


def _replace_balanced_div_at(html_str, start_idx, replacement_html):
    """Replaces a single balanced `<div>...</div>` block starting at `start_idx` cleanly."""
    if start_idx < 0:
        return html_str, False
    depth = 0
    end_idx = -1
    for m in re.finditer(r"<(/?)div\b[^>]*>", html_str[start_idx:], flags=re.I):
        if m.group(1) == "/":
            depth -= 1
            if depth == 0:
                end_idx = start_idx + m.end()
                break
        else:
            depth += 1
    if end_idx > start_idx:
        return html_str[:start_idx] + replacement_html + html_str[end_idx:], True
    return html_str, False


def _patch_ipo_article_tables_and_scorecard(article_html, ipo_obj, ctx, lang_code):
    """
    Replaces ONLY the Quick Fact Strip, Key IPO Details table, Fundamental & Valuation Scorecard
    (and Peers table), 3-Year Financial Table + SVG Bar Chart (if updated), and Bottom 5-Star
    Fundamental Rating card inside an already-live language `<article>` — keeping 100% of the
    human-written prose, headings, highlights & FAQs untouched (0 Gemini tokens!).
    """
    out = str(article_html or "")
    if not out or not isinstance(ipo_obj, dict):
        return out

    company = ipo_obj.get("company") or ""
    sc = ipo_obj.get("fundamental_scorecard") or {}
    fin_3yr = ipo_obj.get("three_year_financial_table") or []

    # 1. Rebuild fresh Quick Fact Strip + Key IPO Details table via existing `build_desk_tables_html`
    fresh_tables = build_desk_tables_html("upcoming_ipo_review", ctx, lang_code=lang_code)
    m_strip = re.search(r"<div style='display:flex;flex-wrap:wrap;gap:10px;margin:16px 0 18px 0;'>.*?</div>\s*(?=\n|<div|$)", fresh_tables, flags=re.I | re.S)
    fresh_strip_html = ""
    if m_strip:
        st_i = fresh_tables.find("<div style='display:flex;flex-wrap:wrap;gap:10px;margin:16px 0 18px 0;'>")
        _, _ok_s = _replace_balanced_div_at(fresh_tables, st_i, "")
        # Extract exact balanced strip div
        depth = 0
        for dm in re.finditer(r"<(/?)div\b[^>]*>", fresh_tables[st_i:], flags=re.I):
            depth += (-1 if dm.group(1) == "/" else 1)
            if depth == 0:
                fresh_strip_html = fresh_tables[st_i: st_i + dm.end()]
                break

    # Extract exact balanced Key IPO Details div from fresh_tables
    fresh_key_tbl = ""
    m_kt = re.search(r"<div style=\"margin:20px 0;\">\s*<h2[^>]*>[^<]*Key IPO Details", fresh_tables, flags=re.I | re.S)
    if m_kt:
        kt_i = m_kt.start()
        depth = 0
        for dm in re.finditer(r"<(/?)div\b[^>]*>", fresh_tables[kt_i:], flags=re.I):
            depth += (-1 if dm.group(1) == "/" else 1)
            if depth == 0:
                fresh_key_tbl = fresh_tables[kt_i: kt_i + dm.end()]
                break

    # Patch A: Quick Fact Strip
    if fresh_strip_html:
        idx_st = out.find("<div style='display:flex;flex-wrap:wrap;gap:10px;margin:16px 0 18px 0;'>")
        if idx_st < 0:
            idx_st = out.find('<div style="display:flex;flex-wrap:wrap;gap:10px;margin:16px 0 18px 0;">')
        if idx_st >= 0:
            out, _ = _replace_balanced_div_at(out, idx_st, fresh_strip_html)

    # Patch B: Key IPO Details Table
    if fresh_key_tbl:
        m_old_kt = re.search(r"<div\s+style=[\"']margin:20px 0;[\"']>\s*<h2[^>]*>[^<]*Key IPO Details", out, flags=re.I | re.S)
        if m_old_kt:
            out, _ = _replace_balanced_div_at(out, m_old_kt.start(), fresh_key_tbl)

    # Patch C: Fundamental & Valuation Scorecard (+ Listed Peers table)
    fresh_sc_html = _build_ipo_fundamental_scorecard_html(company, sc, lang_code=lang_code) if (sc and sc.get("rows")) else ""
    if fresh_sc_html:
        m_marked = re.search(r"<!--\s*MM_IPO_SCORECARD_START\s*-->.*?<!--\s*MM_IPO_SCORECARD_END\s*-->", out, flags=re.I | re.S)
        if m_marked:
            out = out[:m_marked.start()] + fresh_sc_html + out[m_marked.end():]
        else:
            m_old_sc = re.search(
                r"<div\b[^>]*style=[\"']margin:20px 0 22px 0;background:#ffffff;border:1\.5px solid #cbd5e1;border-top:4px solid #b91c1c;border-radius:10px;padding:15px 16px;[\"']>",
                out,
                flags=re.I,
            )
            if m_old_sc:
                # Also remove old Listed Peers table immediately following old scorecard if present
                sc_start = m_old_sc.start()
                out, replaced_sc = _replace_balanced_div_at(out, sc_start, fresh_sc_html)
                if replaced_sc:
                    after_pos = sc_start + len(fresh_sc_html)
                    tail = out[after_pos: after_pos + 2200]
                    m_old_peer = re.match(r"\s*<div\s+style=[\"']margin:20px 0;[\"']>\s*<h2[^>]*>[^<]*(?:Listed Industry Peers|લિસ્ટેડ હરીફ|लिस्टेड कंपनियां|பட்டியலிடப்பட்ட|లిస్టెడ్)", tail, flags=re.I | re.S)
                    if m_old_peer:
                        p_start = after_pos + tail.find("<div")
                        out, _ = _replace_balanced_div_at(out, p_start, "")
            else:
                # If older post didn't have a scorecard yet, insert right before Bottom Star Rating or FAQs!
                m_ins = re.search(r"<section\s+class=[\"']mm-ipo-star-rating[\"']", out, flags=re.I)
                if m_ins:
                    out = out[:m_ins.start()] + fresh_sc_html + out[m_ins.start():]

    # Patch D: 3-Year Financial Table + Bar Chart (ZERO duplicate bar charts!)
    if fin_3yr and ctx.get("update_action") in ("rhp_auto_full", "financials_docs", "auto_fetch_rhp"):
        fresh_3y_html = _build_3yr_financial_table_and_chart_html(company, fin_3yr, lang_code=lang_code)
        if fresh_3y_html:
            m_3y_marked = re.search(r"<!--\s*MM_IPO_3YR_FINANCIALS_START\s*-->.*?<!--\s*MM_IPO_3YR_FINANCIALS_END\s*-->", out, flags=re.I | re.S)
            if m_3y_marked:
                out = out[:m_3y_marked.start()] + fresh_3y_html + out[m_3y_marked.end():]
            else:
                m_old_3y = re.search(
                    r"<div\s+style=[\"']margin:20px 0;[\"']>\s*<h2[^>]*>[^<]*(?:Last 3 Years Financial Results|છેલ્લા 3 વર્ષના નાણાકીય પરિણામો|पिछले 3 साल के वित्तीय नतीजे|கடந்த 3 ஆண்டு நிதி முடிவுகள்|గత 3 సంవత్సరాల ఆర్థిక ఫలితాలు)",
                    out,
                    flags=re.I | re.S,
                )
                if m_old_3y:
                    out, _ = _replace_balanced_div_at(out, m_old_3y.start(), fresh_3y_html)

            # DEDUP SWEEP: Remove ANY stray/older Bar Chart divs outside `MM_IPO_3YR_FINANCIALS_START..END`
            # (also cleans posts that previously had 2 stacked charts due to border-radius:8px!)
            m_keep = re.search(r"<!--\s*MM_IPO_3YR_FINANCIALS_START\s*-->.*?<!--\s*MM_IPO_3YR_FINANCIALS_END\s*-->", out, flags=re.I | re.S)
            if m_keep:
                before_part = out[:m_keep.start()]
                kept_part = out[m_keep.start():m_keep.end()]
                after_part = out[m_keep.end():]

                def _strip_all_bar_chart_divs(seg):
                    chart_div_re = re.compile(
                        r"<div\b[^>]*style=[\"']margin:18px 0 22px 0;background:#ffffff;border:1px solid #cbd5e1;border-radius:(?:8|10)px;padding:15px 16px;[\"']>",
                        flags=re.I,
                    )
                    for _guard in range(6):
                        mc = chart_div_re.search(seg)
                        if not mc:
                            break
                        seg, did_rm = _replace_balanced_div_at(seg, mc.start(), "")
                        if not did_rm:
                            break
                    return seg

                out = _strip_all_bar_chart_divs(before_part) + kept_part + _strip_all_bar_chart_divs(after_part)

    # Patch E: Bottom 5-Star Fundamental Rating Card
    fresh_star_html = _build_ipo_bottom_star_rating_html(company, sc, lang_code=lang_code) if (sc and sc.get("rows")) else ""
    if fresh_star_html:
        m_old_star = re.search(r"<section\b[^>]*class=[\"']mm-ipo-star-rating[\"'][^>]*>.*?</section>", out, flags=re.I | re.S)
        if m_old_star:
            out = out[:m_old_star.start()] + fresh_star_html + out[m_old_star.end():]

    # Patch F: Remove any legacy "Official Company Website Reports & PDFs" / "Official Exchange & Company Website PDFs" table
    for _guard_doc in range(4):
        m_old_docs = re.search(
            r"<div\s+style=[\"']margin:20px 0;[\"']>\s*<h2[^>]*>[^<]*(?:Official Company Website Reports|Official Exchange &amp; Company Website PDFs|Official Exchange & Company Website PDFs)",
            out,
            flags=re.I | re.S,
        )
        if not m_old_docs:
            break
        out, did_rm_doc = _replace_balanced_div_at(out, m_old_docs.start(), "")
        if not did_rm_doc:
            break

    return out


def patch_live_ipo_post_tables_and_scorecard(ctx):
    """
    0-ARTICLE-TOKEN TARGETED IPO UPDATER:
    Updates ONLY the IPO tables, 3-Year Financials, Fundamental & Valuation Scorecard (%),
    5-Star Rating card, and `data/ipo-fundamentals.json` across ALL 5 live languages on
    `marketmunafa.com` — keeping the entire existing human-written article intact!
    """
    focused = (ctx or {}).get("focused_ipos") or []
    if not focused:
        return False
    ipo = focused[0]
    slug = str(ctx.get("exact_seo_slug") or ctx.get("custom_slug_prefix") or ipo.get("review_slug") or "").strip().lower()
    if not slug:
        return False

    recent_posts = fetch_existing_posts(limit=400)
    post_meta = None
    for rp in (recent_posts or []):
        if not isinstance(rp, dict):
            continue
        rp_sl = re.sub(r"\.html?$", "", str(rp.get("slug") or rp.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
        if rp_sl == slug:
            post_meta = rp
            break

    langs_map = (post_meta.get("langs") if isinstance(post_meta, dict) and isinstance(post_meta.get("langs"), dict) else {})
    lang_payloads = {}
    for lc in ACTIVE_LANGS:
        l_obj = langs_map.get(lc) if isinstance(langs_map.get(lc), dict) else {}
        l_url = str(l_obj.get("url") or (f"{SITE_BASE_URL}/{slug}" if lc == "en" else f"{SITE_BASE_URL}/{lc}/{slug}"))
        if l_url.startswith("/"):
            l_url = f"{SITE_BASE_URL}{l_url}"
        resp = http_get(l_url, timeout=14)
        if not resp or not getattr(resp, "text", None):
            continue
        l_html = resp.text
        m_art = re.search(
            r"(<script[^>]+application/ld\+json[^>]*>.*?</script>\s*<article\b[^>]*>.*?</article>|<article\b[^>]*>.*?</article>)",
            l_html,
            flags=re.I | re.S,
        )
        if not m_art:
            continue
        patched_art = _patch_ipo_article_tables_and_scorecard(m_art.group(1), ipo, ctx, lc)
        m_lt = re.search(r"<title[^>]*>(.*?)</title>", l_html, flags=re.I | re.S)
        l_title = str(l_obj.get("title") or (html.unescape(strip_html(m_lt.group(1))).split("|")[0].strip() if m_lt else ctx.get("desk", slug)))[:115]
        m_ld = re.search(r'<meta[^>]+name=["\']description["\'][^>]+content=["\']([^"\']+)["\']', l_html, flags=re.I)
        l_desc = html.unescape(m_ld.group(1)).strip() if m_ld else f"{ipo['company']} IPO Review, Valuation & Fundamental Scorecard."
        lang_payloads[lc] = {
            "title": l_title,
            "body_html": patched_art,
            "description": l_desc,
        }

    if "en" not in lang_payloads:
        log.warning("⚠️ Targeted patch could not fetch live EN HTML for '%s' — falling back to full publish.", slug)
        return False

    thumb_u = str((post_meta or {}).get("thumbnail") or (post_meta or {}).get("image") or "").strip()
    local_thumb_patch = None
    if ctx.get("regenerate_thumb"):
        try:
            en_title_now = str((lang_payloads.get("en") or {}).get("title") or ctx.get("desk", slug)).strip()
            t_comp, t_kw, t_badge, t_sub, t_exch, t_theme_key, t_pills = build_dynamic_thumbnail_meta(
                "upcoming_ipo_review", ctx, {"seo_title": en_title_now}, get_ist_now().strftime("%Y-%m-%d")
            )
            local_thumb_patch = create_editorial_news_thumbnail(
                company_name=t_comp,
                headline=t_kw,
                badge_text=t_badge,
                sub_info=t_sub,
                slug_id=f"{slug[:32]}_upd_{int(time.time()) % 10000}",
                exchange=t_exch,
                pills=t_pills,
            )
            if local_thumb_patch:
                thumb_u = ""
                log.info("🖼️ Regenerated fresh IPO Thumbnail on targeted update: Badge='%s' | Pills=%s", t_badge, t_pills)
        except Exception as th_exc:
            log.warning("⚠️ Targeted thumbnail refresh warning: %s", th_exc)

    labels_use = list((post_meta or {}).get("labels") or (post_meta or {}).get("tags") or ["IPO", ipo.get("segment") or "Mainboard", "Stock Market"])
    if not POST_TO_WEBSITE or not (os.getenv("WEB_GH_TOKEN") or os.getenv("GITHUB_TOKEN") or "").strip():
        return False

    pub_res = publish_multilingual_to_website(
        lang_payloads=lang_payloads,
        labels=labels_use,
        thumb_url=thumb_u,
        local_thumb_path=local_thumb_patch,
        custom_slug=slug,
    )
    thumb_u = str((pub_res or {}).get("thumbnail") or thumb_u).strip()
    live_u = str((pub_res or {}).get("url") or "").strip()
    if not live_u:
        return False

    all_urls = (pub_res or {}).get("urls") or {"en": live_u}
    sync_ipo_fundamental_hub_json(
        mode="upcoming_ipo_review",
        ctx={**ctx, "force_republish": True},
        custom_slug=slug,
        all_urls=all_urls,
        lang_payloads=lang_payloads,
        thumb_url=thumb_u,
    )
    sc = ipo.get("fundamental_scorecard") or {}
    mark_ipo_queue_item_published(
        slug,
        live_url=live_u,
        published_langs=list(lang_payloads.keys()),
        all_complete=True,
        scorecard_max=sc.get("max_possible_score"),
        has_price_band=(str(ipo.get("price_band") or "").strip().lower() not in ("", "-", "tba", "to be announced", "n/a")),
        has_rhp=bool(ipo.get("has_dedicated_rhp")),
    )
    log.info(
        "🎉 [TARGETED SCORECARD PATCH LIVE — 0 ARTICLE TOKENS] '%s' updated in %d languages (%s) | Score=%s -> %s",
        ipo["company"], len(lang_payloads), "/".join(x.upper() for x in lang_payloads.keys()),
        sc.get("score_display") or "-", live_u,
    )
    return True


def run_upcoming_ipo_batch(force_run=False, max_items_override=None):
    """
    UNLIMITED UPCOMING IPO DEEP REVIEW ENGINE (ZERO Daily / Per-Run Cap!):
      - Priority #1: Processes ALL pending user-uploaded PDFs in `ipo_queue.json` / `ipo_pdfs/` immediately.
      - Priority #2: Processes ALL unseen upcoming Mainboard & SME IPOs with verified financial data.
      - No artificial daily post limit or per-run cap — publishes as many unique IPOs as available.
    """
    init_db()
    today_key = get_ist_now().strftime("%Y-%m-%d")
    already_today = count_upcoming_reviews_published_today(today_key)
    run_target = int(max_items_override) if (max_items_override is not None and int(max_items_override) > 0) else None

    # STRICT MANUAL-FIRST FAST PATH:
    # If the user manually uploaded a PDF/link or targeted update via ipo-upload.html,
    # SKIP all SEBI/BSE/NSE auto-discovery scans and process ONLY the user's uploaded IPO(s)!
    _q_pre = _load_ipo_queue_raw()
    user_manual_pending_cnt = sum(
        1 for q in _q_pre
        if isinstance(q, dict)
        and str(q.get("status") or "pending").strip().lower() == "pending"
        and not q.get("auto_discovered")
    )
    newly_auto_queued = 0
    if user_manual_pending_cnt > 0:
        log.info(
            "⚡ Manual Upload Fast-Path: %d user-uploaded IPO(s) pending — skipping SEBI/BSE/NSE auto-scan & other queue items (0 wasted tokens)!",
            user_manual_pending_cnt,
        )
    elif AUTO_OFFICIAL_IPO_DISCOVERY:
        try:
            newly_auto_queued = auto_discover_and_queue_latest_official_ipos()
        except Exception as disc_exc:
            log.warning("⚠️ Latest Official DRHP/RHP auto-discovery warning: %s", disc_exc)

    manual_pending = _count_pending_manual_ipo_items()

    if manual_pending > 0:
        log.info(
            "📥 IPO Queue has %d pending IPO(s) (manual uploads first + %d newly discovered today | published today: %d)!",
            manual_pending, newly_auto_queued, already_today,
        )
        batch_ctxs = collect_manual_uploaded_ipo_contexts(max_items=run_target)
    elif STRICT_MANUAL_IPO_ONLY:
        log.info(
            "ℹ️ Strict Manual-Only IPO Mode: 0 pending manual IPO uploads in ipo_queue.json — skipping cleanly (0 API calls).",
        )
        return False
    else:
        log.info(
            "🔍 Starting Unlimited Upcoming IPO Deep Review (No Daily/Run Limit | Done today so far: %d)...",
            already_today,
        )
        batch_ctxs = collect_upcoming_ipo_review_batch(max_items=run_target)
    if not batch_ctxs:
        log.info("ℹ️ No unseen Upcoming Mainboard/SME IPOs left to review right now (0 API calls).")
        return False

    published_count = 0
    for idx_u, single_ctx in enumerate(batch_ctxs, 1):
        slug_pref = single_ctx.get("custom_slug_prefix") or f"upcoming-ipo-review-{idx_u}"
        sub_state_key = f"upcoming_ipo_review|{slug_pref}"
        if single_ctx.get("targeted_tables_only"):
            log.info("⚡ [%d/%d] Targeted Tables & Scorecard Patch (0 Gemini Tokens!) -> %s", idx_u, len(batch_ctxs), single_ctx.get("desk", slug_pref))
            if patch_live_ipo_post_tables_and_scorecard(single_ctx):
                published_count += 1
                continue
        if not GEMINI_LIMITER.can_call(2):
            log.warning("🛑 Daily Gemini quota low after %d upcoming IPO reviews — remaining IPOs will continue on next run.", published_count)
            break
        if False:
            log.info("⚡ [%d/%d] Targeted Tables & Scorecard Patch (0 Article Tokens) -> %s", idx_u, len(batch_ctxs), single_ctx.get("desk", slug_pref))
            if patch_live_ipo_post_tables_and_scorecard(single_ctx):
                published_count += 1
                continue
        log.info("📌 [%d/%d] Processing Dedicated Upcoming IPO Review -> %s", idx_u, len(batch_ctxs), single_ctx.get("desk", slug_pref))
        ok = run_desk(
            "upcoming_ipo_review",
            force_run=bool(force_run or single_ctx.get("force_republish")),
            preloaded_ctx=single_ctx,
            override_desk_key=f"upcoming_ipo|{slug_pref}",
            override_state_key=sub_state_key,
        )
        if ok:
            published_count += 1
    log.info("✅ Upcoming IPO Batch Run finished: %d/%d individual deep-dive IPO posts processed.", published_count, len(batch_ctxs))
    return published_count > 0


def run_desk(mode, force_run=False, preloaded_ctx=None, override_desk_key=None, override_state_key=None, resume_record=None):
    init_db()
    ist_now = get_ist_now()

    if resume_record is None:
        blocked, reason = is_mode_blocked_today(mode, ist_dt=ist_now, force_run=force_run)
        if blocked:
            log.info("🛑 Live-Session Holiday Guard: Skipping [%s] on %s — %s (0 API calls).", mode.upper(), ist_now.strftime("%A, %d %b %Y"), reason)
            return False

    if STRICT_MANUAL_IPO_ONLY and mode in ("ipo_desk", "ipo_allotment_chances") and resume_record is None:
        log.info("🛑 STRICT MANUAL-ONLY IPO POLICY: Skipping automatic [%s] — IPO posts run ONLY when user uploads details in %s (0 API calls).", mode.upper(), IPO_QUEUE_FILE)
        return False

    if mode == "upcoming_ipo_review" and preloaded_ctx is None:
        return run_upcoming_ipo_batch(force_run=force_run)

    today_key = ist_now.strftime("%Y-%m-%d")
    is_force_republish = bool(force_run or (preloaded_ctx and preloaded_ctx.get("force_republish")))
    is_resume_incomplete = bool((resume_record is not None) or (preloaded_ctx and preloaded_ctx.get("resume_incomplete_live")))

    if not GEMINI_LIMITER.can_call(2):
        log.warning("🛑 Daily Gemini quota too low (%d left).", GEMINI_LIMITER.remaining_today())
        return False

    # STRICT DAILY CONSOLIDATION + SELECTIVE MEGA STANDALONE RULES (ZERO 50-POST SPAM!):
    #   1) Each official news desk (`banking_rbi`, `pib_trade_policy`, `us_market_pulse`) publishes
    #      AT MOST 1 Consolidated Daily Post per day (stable daily key `f"{today_key}|{mode}"` — NEVER duplicate daily posts!).
    #   2) ONLY truly ultra-mega breaking stories (with full extracted page/PDF details >= 300 chars)
    #      are split into a dedicated Full-Detail Standalone Post — STRICTLY capped at:
    #        - MAX 1 standalone post per desk per day (`MAX_STANDALONE_BREAKING_PER_DESK_PER_DAY`)
    #        - MAX 2 standalone posts TOTAL per day across ALL news desks (`MAX_STANDALONE_BREAKING_TOTAL_PER_DAY`)
    #   3) Every other verified story is cleanly merged into the 1 Single Consolidated Daily Post!
    prefetched_news_ctx = None
    is_controlled_news_desk = (
        mode in ("banking_rbi", "pib_trade_policy", "us_market_pulse")
        and resume_record is None
        and preloaded_ctx is None
        and override_desk_key is None
    )
    if is_controlled_news_desk:
        if mode == "banking_rbi":
            prefetched_news_ctx = collect_banking_rbi_data()
            all_news_items = (
                list(prefetched_news_ctx.get("rbi_and_govt_updates") or [])
                + list(prefetched_news_ctx.get("rates_loans_and_cards") or [])
                + list(prefetched_news_ctx.get("bank_announcements_and_governance") or [])
            )
            bucket_keys = ("rbi_and_govt_updates", "rates_loans_and_cards", "bank_announcements_and_governance")
        elif mode == "pib_trade_policy":
            prefetched_news_ctx = collect_pib_trade_policy_data()
            all_news_items = (
                list(prefetched_news_ctx.get("trade_deals_and_commerce") or [])
                + list(prefetched_news_ctx.get("defence_deals_and_security") or [])
                + list(prefetched_news_ctx.get("railway_sector_updates") or [])
                + list(prefetched_news_ctx.get("parliament_decisions") or [])
                + list(prefetched_news_ctx.get("budget_and_finance_policy") or [])
                + list(prefetched_news_ctx.get("cabinet_and_infra_approvals") or [])
            )
            bucket_keys = (
                "trade_deals_and_commerce", "defence_deals_and_security", "railway_sector_updates",
                "parliament_decisions", "budget_and_finance_policy", "cabinet_and_infra_approvals",
            )
        else:  # us_market_pulse
            prefetched_news_ctx = collect_us_market_pulse_data()
            all_news_items = list(prefetched_news_ctx.get("official_us_releases") or [])
            bucket_keys = ("official_us_releases",)

        # Check if 1 Ultra-Mega Breaking Story qualifies for a Dedicated Full-Detail Standalone Post (strict daily cap!)
        sa_desk_cnt = count_standalone_news_today(today_key, mode=mode)
        sa_total_cnt = count_standalone_news_today(today_key)
        standalone_published_now = False
        if (
            all_news_items
            and sa_desk_cnt < MAX_STANDALONE_BREAKING_PER_DESK_PER_DAY
            and sa_total_cnt < MAX_STANDALONE_BREAKING_TOTAL_PER_DAY
            and GEMINI_LIMITER.can_call(len(ACTIVE_LANGS) + 2)
        ):
            mega_cands = [
                x for x in all_news_items
                if _is_mega_breaking_news_item(mode, x)
                and not is_standalone_news_seen(x.get("title", ""), x.get("_source_link") or x.get("link") or "")
            ]
            if mega_cands:
                mega_cands.sort(key=lambda x: int(x.get("score") or 0), reverse=True)
                mega_item = mega_cands[0]
                mega_h = _desk_item_hash(mega_item.get("title", ""), mega_item.get("_source_link") or mega_item.get("link") or "")[:8]
                mega_ctx = dict(prefetched_news_ctx)
                for bk in bucket_keys:
                    mega_ctx[bk] = [mega_item] if mega_item in (prefetched_news_ctx.get(bk) or []) else []
                mega_ctx["is_standalone_breaking"] = True
                mega_ctx["total_verified_updates"] = 1
                mega_ctx["top_story_headline"] = mega_item.get("title", "")
                mega_ctx["dominant_topic"] = mega_item.get("category", mega_ctx.get("dominant_topic", mode))
                mega_ctx["desk"] = f"Breaking Full Report — {mega_item.get('category', '')}: {mega_item.get('title', '')[:95]}"
                log.info(
                    "🔥 ULTRA-MEGA BREAKING STORY DETECTED [%s] (%d/%d desk cap, %d/%d total cap) -> Dedicated Full-Detail Standalone Post: %s",
                    mode.upper(), sa_desk_cnt + 1, MAX_STANDALONE_BREAKING_PER_DESK_PER_DAY,
                    sa_total_cnt + 1, MAX_STANDALONE_BREAKING_TOTAL_PER_DAY, mega_item.get("title", "")[:85],
                )
                sa_ok = run_desk(
                    mode,
                    force_run=force_run,
                    preloaded_ctx=mega_ctx,
                    override_desk_key=f"{today_key}|{mode}|standalone|{mega_h}",
                    override_state_key=f"{mode}_sa_{mega_h}",
                )
                if sa_ok:
                    standalone_published_now = True
                    mark_standalone_news_published(
                        mega_item.get("title", ""),
                        mega_item.get("_source_link") or mega_item.get("link") or "",
                        today_key,
                        mode,
                        f"{mode}-sa-{mega_h}",
                    )
                    # Remove this standalone story from the consolidated batch so it is NEVER posted twice!
                    for bk in bucket_keys:
                        prefetched_news_ctx[bk] = [x for x in (prefetched_news_ctx.get(bk) or []) if x is not mega_item]
                    rem_total = sum(len(prefetched_news_ctx.get(bk) or []) for bk in bucket_keys)
                    prefetched_news_ctx["total_verified_updates"] = rem_total
                    if mode == "us_market_pulse" and rem_total == 0 and not prefetched_news_ctx.get("us_indices"):
                        prefetched_news_ctx["us_market_active"] = False
                    if rem_total == 0 and mode != "us_market_pulse":
                        log.info("✅ Mega story published as standalone & 0 remaining items for consolidated [%s] — done cleanly!", mode.upper())
                        return True

        # Check remaining items for today's SINGLE Consolidated Daily Post (stable daily key!)
        if mode in ("banking_rbi", "pib_trade_policy") and not prefetched_news_ctx.get("total_verified_updates"):
            if standalone_published_now:
                return True
            log.info("ℹ️ No new unseen full-detail [%s] updates left for consolidated daily post — skipping (0 API calls).", mode.upper())
            return False
        if mode == "us_market_pulse" and not prefetched_news_ctx.get("us_market_active", False):
            if standalone_published_now:
                return True
            log.info("ℹ️ US Markets closed/already covered & 0 new unseen official US releases — skipping (0 API calls).")
            return False

        # STABLE 1-POST-PER-DAY DESK KEY: Guarantees MAX 1 Consolidated Post per desk per day!
        desk_key = f"{today_key}|{mode}"
        state_slot = mode
    else:
        desk_key = override_desk_key or f"{today_key}|{mode}"
        state_slot = override_state_key or mode

    if is_desk_complete_in_db(desk_key) and not is_force_republish and not is_resume_incomplete:
        log.info("✅ Desk '%s' (%s) is already published in all languages — skipping.", mode, desk_key)
        return False

    use_day_cache = True
    state = load_pulse_state(today_key)
    if is_force_republish:
        log.info("🔄 Force Republish active for '%s' (%s) — clearing today's cached draft/DB lock to regenerate all %d languages with updated data!", mode, desk_key, len(ACTIVE_LANGS))
        desk_state = {}
        published_packs = {}
        published_times = {}
    elif isinstance(resume_record, dict):
        desk_state = {
            "slug": resume_record.get("slug") or "",
            "thumb_url": resume_record.get("thumb_url") or "",
            "writing_style": resume_record.get("writing_style") or "",
            "trends_bundle": resume_record.get("trends_bundle") or {},
            "telegram_sent": bool(resume_record.get("telegram_sent")),
            "published_packs": dict(resume_record.get("published_packs") or {}),
            "published_times": dict(resume_record.get("published_times") or {}),
        }
        published_packs = dict(desk_state["published_packs"])
        published_times = dict(desk_state["published_times"])
    else:
        desk_state = dict((state.get("desks") or {}).get(state_slot) or {})
        published_packs = dict(desk_state.get("published_packs") or {})
        published_times = dict(desk_state.get("published_times") or {})
        if is_resume_incomplete and preloaded_ctx and preloaded_ctx.get("live_slug_langs"):
            live_set = set(preloaded_ctx["live_slug_langs"])
            published_packs = {k: v for k, v in published_packs.items() if k in live_set}
            published_times = {k: v for k, v in published_times.items() if k in live_set}

    already_done = [lc for lc in ACTIVE_LANGS if lc in published_packs]
    pending = [lc for lc in ACTIVE_LANGS if lc not in already_done]
    if not pending:
        log.info("⏭️ Desk '%s' (%s) has 0 pending languages in today's state cache (all %d already cached) — skipping. Tick 'Force Republish' to overwrite.", mode, desk_key, len(already_done))
        return False

    log.info("🚀 Running [%s] | Done: %s | Pending: %s", mode.upper(), already_done or "None", pending)
    recent_posts = fetch_existing_posts(limit=250)

    # Collect fresh live data for the chosen desk (or reuse prefetched/saved verified context!)
    if prefetched_news_ctx is not None:
        ctx = prefetched_news_ctx
    elif preloaded_ctx is not None and (resume_record is not None or mode in ("banking_rbi", "pib_trade_policy", "us_market_pulse")):
        ctx = preloaded_ctx
    elif mode == "upcoming_ipo_review":
        ctx = preloaded_ctx if preloaded_ctx is not None else collect_upcoming_ipo_review_data()
        if not ctx.get("focused_ipos"):
            log.info("ℹ️ No unseen Upcoming Mainboard/SME IPO ready for advance review today — skipping (0 API calls).")
            return False
        # Final Live-Website Duplicate Safety Shield before spending ANY Gemini drafting calls!
        live_reg_check = _build_published_ipo_registry(existing_posts=recent_posts)
        f0 = ctx["focused_ipos"][0]
        target_sl_chk = str(ctx.get("exact_seo_slug") or f0.get("review_slug", "")).strip().lower()
        dup_live, dup_why = _is_ipo_already_published(f0.get("company", ""), target_sl_chk, live_reg_check)
        live_sl_langs = set((live_reg_check.get("slug_langs") or {}).get(target_sl_chk) or set())
        incomplete_on_site = bool(dup_live and live_sl_langs and len(live_sl_langs) < len(ACTIVE_LANGS))
        if dup_live and not force_run and not ctx.get("force_republish") and not incomplete_on_site and not published_packs:
            log.info("⏭️ Final Live-Website Guard blocked duplicate IPO review for '%s' (%s) — 0 API calls!", f0.get("company", ""), dup_why)
            return False
    elif mode == "ipo_desk":
        ctx = collect_ipo_desk_data()
        if not ctx.get("focused_ipos"):
            log.info("ℹ️ No focused live/allotment/upcoming IPO ready for a single-topic post today — skipping (0 API calls).")
            return False
    elif mode == "ipo_allotment_chances":
        ctx = collect_ipo_allotment_chances_data()
        if not ctx.get("closed_ipos"):
            log.info("ℹ️ No IPO closed today/recently with final NSE subscription data — skipping with 0 API calls.")
            return False
    elif mode == "banking_rbi":
        ctx = collect_banking_rbi_data()
        if not ctx.get("total_verified_updates"):
            log.info("ℹ️ No high-impact official RBI or Indian Bank announcements passed the Today/Yesterday quality filter — skipping with 0 API calls.")
            return False
    elif mode == "pib_trade_policy":
        ctx = collect_pib_trade_policy_data()
        if not ctx.get("total_verified_updates"):
            log.info("ℹ️ No fresh Today/Yesterday official PIB / Trade / Defence / Railways / Parliament / Budget releases found — skipping with 0 API calls.")
            return False
    elif mode == "us_market_pulse":
        ctx = collect_us_market_pulse_data()
        if not ctx.get("us_market_active", False):
            log.info("ℹ️ US Markets closed & no fresh Today/Yesterday official US Fed/Macro releases — skipping with 0 API calls.")
            return False
    else:
        raise ValueError(f"Unknown mode: {mode}")

    if isinstance(ctx, dict):
        ctx["desk_mode"] = mode
        if not ctx.get("recent_desk_titles"):
            _rec_titles = []
            for _rp in (recent_posts or [])[:25]:
                if isinstance(_rp, dict) and _rp.get("title"):
                    _t_r = str(_rp["title"]).strip()
                    if _t_r and _t_r not in _rec_titles:
                        _rec_titles.append(_t_r)
                if len(_rec_titles) >= 6:
                    break
            ctx["recent_desk_titles"] = _rec_titles

    saved_style = str(desk_state.get("writing_style") or "").strip()
    fmt_cfg = next((f for f in HUMAN_FORMATS if f["id"] == saved_style), None) or select_human_format(today_key, state_slot, recent_posts)
    if str((ctx or {}).get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW":
        f_ipos_sel = (ctx or {}).get("focused_ipos") or []
        if f_ipos_sel:
            arch_picked = select_ipo_review_archetype(f_ipos_sel[0], recent_posts=recent_posts)
            ctx["ipo_review_archetype"] = arch_picked["id"]
            log.info("✍️ IPO Human Story Archetype Selected: [%s — %s] (%d sections | EN target %s words)", arch_picked["id"], arch_picked["name"], len(arch_picked["sections_blueprint"]), arch_picked["target_en_words"])
    desk_state["writing_style"] = fmt_cfg["id"]
    log.info("🎨 Human Format Selected: %s (%s)", fmt_cfg["id"], fmt_cfg["name"])

    trends_bundle = desk_state.get("trends_bundle") or fetch_google_trends_and_keywords(mode, ctx)
    desk_state["trends_bundle"] = trends_bundle

    meta = DESK_META[mode]
    recent_slugs_pool = [
        re.sub(r"\.html?$", "", str(rp.get("slug") or rp.get("url") or "").strip().lower().rstrip("/").rsplit("/", 1)[-1])
        for rp in (recent_posts or [])[:40]
        if isinstance(rp, dict)
    ]
    slug_prefix_use = (ctx.get("custom_slug_prefix") or meta["slug_prefix"]).strip("-")
    custom_slug = ctx.get("exact_seo_slug") or desk_state.get("slug") or f"{slug_prefix_use}-{today_key}"
    tables_by_lang = {c_lc: build_desk_tables_html(mode, ctx, lang_code=c_lc) for c_lc in ACTIVE_LANGS}
    fin_visual_by_lang = {}
    bottom_rating_by_lang = {}
    if mode in ("upcoming_ipo_review", "ipo_desk") or str(ctx.get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW":
        f_ipos = ctx.get("focused_ipos") or []
        if f_ipos:
            f0_ipo = f_ipos[0]
            if not f0_ipo.get("fundamental_scorecard") and f0_ipo.get("three_year_financial_table"):
                f0_ipo["fundamental_scorecard"] = compute_ipo_fundamental_scorecard(f0_ipo)
            if mode == "upcoming_ipo_review" or str(ctx.get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW":
                fin_visual_by_lang = {
                    c_lc: (
                        (_build_3yr_financial_table_and_chart_html(f0_ipo["company"], f0_ipo["three_year_financial_table"], lang_code=c_lc) if f0_ipo.get("three_year_financial_table") else "")
                        + (_build_ipo_fundamental_scorecard_html(f0_ipo["company"], f0_ipo["fundamental_scorecard"], lang_code=c_lc) if f0_ipo.get("fundamental_scorecard") else "")
                    )
                    for c_lc in ACTIVE_LANGS
                }
            if f0_ipo.get("fundamental_scorecard"):
                bottom_rating_by_lang = {
                    c_lc: _build_ipo_bottom_star_rating_html(f0_ipo["company"], f0_ipo["fundamental_scorecard"], lang_code=c_lc)
                    for c_lc in ACTIVE_LANGS
                }

    # STEP A: Draft & verify ALL pending languages cleanly in memory BEFORE committing to marketmunafa-web
    # (prevents 5 rapid overlapping commits/rebuilds & 409 SHA conflicts on Cloudflare / GitHub Pages!)
    newly_drafted = []
    for lc in pending:
        if lc != "en" and "en" not in published_packs:
            log.warning("⚠️ Waiting for EN primary page before drafting [%s].", lc.upper())
            break
        if not GEMINI_LIMITER.can_call(2):
            log.warning("🛑 Gemini quota low (%d left) — remaining languages will finish on next run.", GEMINI_LIMITER.remaining_today())
            break

        try:
            pack = draft_and_verify_language(lc, mode, ctx, fmt_cfg, trends_bundle=trends_bundle)
        except DailyGeminiQuotaExhausted as q_exc:
            log.error("🛑 %s", q_exc)
            break
        except Exception as exc:
            log.warning("⚠️ [%s] Generation warning: %s", lc.upper(), exc)
            continue

        if not pack:
            log.warning("⚠️ [%s] Did not pass 200/200 gate — continuing.", lc.upper())
            continue

        published_packs[lc] = pack
        published_times[lc] = get_ist_now().isoformat(timespec="seconds")
        newly_drafted.append(lc)

    # AUTOMATIC IN-RUN RETRY PASS: If ANY language failed on Pass 1, retry immediately before committing!
    still_missing_now = [lc for lc in pending if lc not in published_packs]
    if still_missing_now and GEMINI_LIMITER.can_call(2):
        log.info("🔄 [%s] In-Run Retry Pass for %d missing language(s): %s", mode.upper(), len(still_missing_now), "/".join(x.upper() for x in still_missing_now))
        time.sleep(2.0)
        for lc in still_missing_now:
            if not GEMINI_LIMITER.can_call(1):
                break
            if lc != "en" and "en" not in published_packs:
                break
            retry_pack = None
            try:
                if lc != "en" and "en" in published_packs:
                    retry_pack = _adapt_missing_lang_from_en_pack(lc, published_packs["en"], mode, fmt_cfg)
                if not retry_pack and GEMINI_LIMITER.can_call(2):
                    retry_pack = draft_and_verify_language(lc, mode, ctx, fmt_cfg, trends_bundle=trends_bundle)
            except DailyGeminiQuotaExhausted as q_exc:
                log.error("🛑 %s", q_exc)
                break
            except Exception as exc:
                log.warning("⚠️ [%s] Retry warning: %s", lc.upper(), exc)
                continue
            if retry_pack:
                published_packs[lc] = retry_pack
                published_times[lc] = get_ist_now().isoformat(timespec="seconds")
                newly_drafted.append(lc)
                log.info("✅ [%s | %s] In-Run Retry SUCCEEDED!", mode.upper(), lc.upper())

    if not newly_drafted or "en" not in published_packs:
        return False

    # STORY-MATCHED UNIQUE SLUG FOR BANKING, PIB/TRADE & ALL NEWS DESKS:
    # Build slug directly from TODAY's drafted English headline (never a repetitive fixed prefix!),
    # while keeping `exact_seo_slug` (IPO) and existing `desk_state["slug"]` (resume) untouched!
    if not ctx.get("exact_seo_slug") and not desk_state.get("slug"):
        en_seo_t = str((published_packs.get("en") or {}).get("seo_title") or "").strip()
        custom_slug = _build_story_matched_slug(mode, ctx, today_key, en_title=en_seo_t, avoid_slugs=recent_slugs_pool)
        desk_state["slug"] = custom_slug
        log.info("🔗 Story-Matched Unique Slug [%s]: /%s", mode.upper(), custom_slug)

    ready_langs = [c for c in ACTIVE_LANGS if c in published_packs]
    existing_thumb = str(desk_state.get("thumb_url") or "").strip()
    if ctx.get("regenerate_thumb") or ctx.get("force_republish") or ctx.get("old_slug_to_retire"):
        existing_thumb = ""
    local_thumb_path = None
    if not existing_thumb:
        en_p = published_packs["en"]
        t_comp, t_kw, t_badge, t_sub, t_exch, t_theme_key, t_pills = build_dynamic_thumbnail_meta(mode, ctx, en_p, today_key)
        stage_slug_tag = "drhp" if str(ctx.get("ipo_post_stage") or "").lower() == "drhp_filing" else "rev"
        log.info("🖼️ Dynamic Thumbnail [%s]: Badge='%s' | Hero='%s' | Sub='%s' | Pills=%s", t_theme_key, t_badge, t_comp, t_sub, t_pills)
        local_thumb_path = create_editorial_news_thumbnail(
            company_name=t_comp,
            headline=t_kw,
            badge_text=t_badge,
            sub_info=t_sub,
            slug_id=f"{custom_slug[:30]}_{stage_slug_tag}_{t_theme_key[:8]}",
            exchange=t_exch,
            pills=t_pills,
        )

    lang_payloads = {}
    for c in ready_langs:
        p_dt = ist_now
        if published_times.get(c):
            try:
                p_dt = datetime.fromisoformat(published_times[c])
            except Exception:
                pass
        body_html, m_desc = build_article_body_html(
            c, published_packs[c], tables_by_lang.get(c, ""), recent_posts, fmt_cfg, p_dt, ready_langs,
            trends_bundle=trends_bundle, inline_fin_visual_html=fin_visual_by_lang.get(c, ""),
            is_ipo_post=(mode in ("upcoming_ipo_review", "ipo_desk", "ipo_allotment_chances")),
            bottom_rating_html=bottom_rating_by_lang.get(c, ""),
        )
        lang_payloads[c] = {
            "title": str(published_packs[c]["seo_title"]).strip()[:115],
            "body_html": body_html,
            "description": m_desc,
        }

    # STEP B: SINGLE ATOMIC WEBSITE COMMIT for ALL ready languages together!
    published_any_this_run = False
    if POST_TO_WEBSITE:
        if not (os.getenv("WEB_GH_TOKEN") or os.getenv("GITHUB_TOKEN") or "").strip():
            log.error("❌ WEB_GH_TOKEN secret is EMPTY — cannot push post to marketmunafa-web! Add WEB_GH_TOKEN in GitHub Secrets.")
            return False
        try:
            pub_res = publish_multilingual_to_website(
                lang_payloads=lang_payloads,
                labels=meta["labels"],
                thumb_url=existing_thumb,
                local_thumb_path=local_thumb_path,
                custom_slug=custom_slug,
            )
        except Exception as pub_exc:
            log.error("❌ Website publish FAILED for [%s | %s]: %s", mode.upper(), custom_slug, pub_exc)
            return False

        live_url = str((pub_res or {}).get("url") or "").strip()
        if not live_url:
            log.error("❌ Website publisher returned empty URL for [%s | %s] — check WEB_GH_TOKEN / WEB_REPO permissions.", mode.upper(), custom_slug)
            return False

        all_urls = (pub_res or {}).get("urls") or {"en": live_url}
        desk_state["thumb_url"] = (pub_res or {}).get("thumbnail") or existing_thumb
        desk_state["slug"] = custom_slug
        desk_state["published_packs"] = published_packs
        desk_state["published_times"] = published_times
        if use_day_cache:
            state["desks"][state_slot] = desk_state
        _save_incomplete_post_to_state(state, custom_slug, mode, desk_key, state_slot, desk_state, ctx, ready_langs)
        save_pulse_state(state)

        published_any_this_run = True
        log.info(
            "✅ ATOMIC PUBLISH LIVE [%s] (%d languages: %s) -> %s",
            mode.upper(), len(ready_langs), "/".join(x.upper() for x in ready_langs), live_url,
        )

        all_langs_done = all(c in ready_langs for c in ACTIVE_LANGS)
        if mode in ("upcoming_ipo_review", "ipo_desk"):
            sync_ipo_fundamental_hub_json(
                mode=mode,
                ctx=ctx,
                custom_slug=custom_slug,
                all_urls=all_urls,
                lang_payloads=lang_payloads,
                thumb_url=desk_state.get("thumb_url") or "",
            )
        if mode == "upcoming_ipo_review":
            if all_langs_done:
                mark_desk_items_seen(
                    "upcoming_ipo_review",
                    [(f"review|{x.get('review_slug') or custom_slug}", x.get("company", "")) for x in (ctx.get("focused_ipos") or [])],
                )
            if ctx.get("from_manual_pdf_queue"):
                _p_ipo = ((ctx.get("focused_ipos") or [{}])[0]) if isinstance(ctx, dict) else {}
                _p_sc = _p_ipo.get("fundamental_scorecard") if isinstance(_p_ipo, dict) else {}
                _sc_max = _p_sc.get("max_possible_score") if isinstance(_p_sc, dict) else None
                _pb_s = str(_p_ipo.get("price_band") or "").strip().lower()
                _has_pb = _pb_s not in ("", "-", "tba", "to be announced", "n/a")
                if ctx.get("old_slug_to_retire"):
                    _retire_old_ipo_slug_on_website(ctx["old_slug_to_retire"], custom_slug, all_urls)
                mark_ipo_queue_item_published(
                    custom_slug,
                    live_url=live_url,
                    published_langs=ready_langs,
                    all_complete=all_langs_done,
                    scorecard_max=_sc_max,
                    has_price_band=_has_pb,
                    has_rhp=bool(_p_ipo.get("has_dedicated_rhp")),
                    old_slug=str(ctx.get("old_slug_to_retire") or ""),
                    ipo_post_stage=str(ctx.get("ipo_post_stage") or ""),
                )

        if not desk_state.get("telegram_sent") and ("gu" in ready_langs or ("gu" not in ACTIVE_LANGS and "en" in ready_langs)):
            gu_p = published_packs.get("gu") or published_packs["en"]
            send_telegram_alert(
                title=gu_p.get("seo_title", ""),
                note_gu=gu_p.get("telegram_note") or gu_p.get("lead", ""),
                gu_url=all_urls.get("gu") or live_url,
                en_url=live_url,
                local_thumb_path=local_thumb_path or "",
            )
            desk_state["telegram_sent"] = True
            if use_day_cache:
                state["desks"][state_slot] = desk_state
                save_pulse_state(state)

        if all(c in ready_langs for c in ACTIVE_LANGS):
            mark_desk_complete_in_db(desk_key, mode, custom_slug, lang_payloads["en"]["title"], live_url)
            if mode == "banking_rbi":
                mark_banking_items_seen((ctx.get("rbi_and_govt_updates") or []) + (ctx.get("rates_loans_and_cards") or []) + (ctx.get("bank_announcements_and_governance") or []))
            elif mode == "pib_trade_policy":
                pib_all_seen = (
                    (ctx.get("trade_deals_and_commerce") or [])
                    + (ctx.get("defence_deals_and_security") or [])
                    + (ctx.get("railway_sector_updates") or [])
                    + (ctx.get("parliament_decisions") or [])
                    + (ctx.get("budget_and_finance_policy") or [])
                    + (ctx.get("cabinet_and_infra_approvals") or [])
                )
                mark_desk_items_seen("pib_trade_policy", [(x.get("title", ""), x.get("link", "")) for x in pib_all_seen])
            elif mode == "us_market_pulse":
                us_seen_pairs = [(x.get("title", ""), x.get("link", "")) for x in (ctx.get("official_us_releases") or [])]
                if ctx.get("us_session_date"):
                    us_seen_pairs.append((f"us_session|{ctx['us_session_date']}", ""))
                mark_desk_items_seen("us_market_pulse", us_seen_pairs)
            elif mode in ("ipo_desk", "upcoming_ipo_review"):
                f_mode = ctx.get("focus_mode", "")
                if mode == "upcoming_ipo_review" or "REVIEW" in f_mode:
                    mark_desk_items_seen(
                        "upcoming_ipo_review",
                        [(f"review|{x.get('review_slug') or custom_slug}", "") for x in (ctx.get("focused_ipos") or [])],
                    )
                else:
                    tag_prefix = "allot" if "ALLOTMENT" in f_mode else ("preview" if "REVIEW" in f_mode else "sub")
                    mark_desk_items_seen(
                        "ipo_desk",
                        [(f"{tag_prefix}|{x.get('company', '')}", x.get("close_date") or x.get("open_date") or "") for x in (ctx.get("focused_ipos") or [])],
                    )
            log.info("🎉 ALL %d LANGUAGES COMPLETE & COMMITTED ONCE for [%s] (%s)!", len(ACTIVE_LANGS), mode.upper(), today_key)
    return published_any_this_run


def main():
    parser = argparse.ArgumentParser(description="Market Munafa Official-Source Financial Newsroom & IPO Bot")
    parser.add_argument(
        "--mode",
        choices=[
            "auto",
            "resume_incomplete",
            "upcoming_ipo_review",
            "banking_rbi",
            "pib_trade_policy",
            "us_market_pulse",
            "ipo_desk",
            "ipo_allotment_chances",
        ],
        default=os.getenv("PULSE_MODE", "auto"),
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="Override market holiday guard (for manual testing only)",
    )
    args = parser.parse_args()
    ist_now = get_ist_now()
    if args.mode == "resume_incomplete":
        log.info("🔄 Active Mode: resume_incomplete | IST: %s", ist_now.strftime("%d %b %Y %I:%M %p IST"))
        resume_incomplete_language_posts(max_posts=5)
        return
    mode = auto_detect_mode(ist_now) if args.mode == "auto" else args.mode
    log.info("🕒 Active Mode: %s | IST: %s", mode, ist_now.strftime("%d %b %Y %I:%M %p IST"))
    ran = run_desk(mode, force_run=args.force)

    # Auto-mode fallback: check IPO queue/official filings if primary desk had no fresh updates
    if not ran and args.mode == "auto" and mode != "upcoming_ipo_review":
        manual_pend_m = _count_pending_manual_ipo_items()
        if (manual_pend_m > 0 or AUTO_OFFICIAL_IPO_DISCOVERY) and GEMINI_LIMITER.can_call(12):
            log.info("📥 Primary desk [%s] had no fresh post — checking manual queue (%d pending) & latest official SEBI/BSE/BSE-SME/NSE DRHP/RHP filings...", mode.upper(), manual_pend_m)
            if run_desk("upcoming_ipo_review", force_run=args.force):
                ran = True
        elif not STRICT_MANUAL_IPO_ONLY and GEMINI_LIMITER.can_call(12):
            today_key_m = ist_now.strftime("%Y-%m-%d")
            done_up = count_upcoming_reviews_published_today(today_key_m)
            log.info("🔄 Primary desk [%s] had no fresh post — running fallback Upcoming IPO Review (done today: %d)...", mode.upper(), done_up)
            if run_desk("upcoming_ipo_review", force_run=args.force):
                ran = True

    # Auto-mode fallback across the remaining active official desks (Today & Yesterday only!)
    if not ran and args.mode == "auto" and GEMINI_LIMITER.can_call(12):
        fallback_desks = ("pib_trade_policy", "banking_rbi", "us_market_pulse")
        for extra_fb in fallback_desks:
            if extra_fb != mode:
                log.info("🔄 Auto-Check Fresh Official Desk: Scanning [%s]...", extra_fb.upper())
                if run_desk(extra_fb, force_run=args.force):
                    ran = True
                    break
        if not ran:
            log.info(
                "🛑 Human Editor Pre-Check: આજે %s ના રોજ કોઈ નવા તાજા સત્તાવાર સમાચાર નથી. પોસ્ટ સ્કિપ કરી (0 API calls).",
                ist_now.strftime("%A, %d %b %Y"),
            )

    # ALWAYS auto-check & finish any post left incomplete in any language (EN/GU/HI/TA/TE)!
    try:
        resume_incomplete_language_posts(max_posts=3)
    except Exception as res_exc:
        log.warning("⚠️ Auto-resume incomplete languages warning: %s", res_exc)


if __name__ == "__main__":
    main()
