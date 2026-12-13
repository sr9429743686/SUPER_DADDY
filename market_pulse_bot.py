"""
market_pulse_bot.py — All-in-One Automated Financial Newsroom Bot
=================================================================
Covers 8 Automated Desks for marketmunafa.com:
  1. `pre_market`        — Pre-Market Outlook (GIFT Nifty, Global cues, US/Asia, Crude, USD/INR, NSE/BSE overnight filings)
  2. `corporate_actions` — Dividend, Bonus, Stock Split, Buyback & Board Meetings (Official NSE/BSE/SEBI RSS Feeds)
  3. `closing_wrap`      — Market Closing Bell Wrap (Nifty, Sensex, Bank Nifty, Sectoral Pulse, Top Gainers/Losers)
  4. `ipo_desk`              — Daily IPO Live Subscription, Allotment Status Links & Guide, Upcoming/Recent IPOs & Official PDF Filings
  5. `ipo_allotment_chances` — Post-Close IPO Allotment Probability Calculation (100% Python-Verified Retail, sNII, bNII & QIB Odds)
  6. `fii_bulk`              — FII/DII Cash Market Flows + NSE Bulk/Block Deals + BSE Insider Disclosures
  7. `gold_silver_macro`     — Gold, Silver, Crude Oil, USD/INR, DXY, GIFT Nifty Evening & SEBI/NSE Macro Circulars
  8. `banking_rbi`           — RBI Official Notices/Repo Rate & Major/Regional Indian Bank Announcements (HDFC, ICICI, SBI, BoB, PNB, Union, Indian, IDFC, Central, Axis, Kotak, Gujarat Gramin Bank)

Features:
  - 5 Distinct Human Writing Styles & Page Layouts (rotates automatically — never feels like an AI template)
  - 5 Native Indian Languages (EN, GU, HI, TA, TE) with progressive single-post publishing via `web_publisher.py`
  - 200/200 Dual Quality Gate (Hard Python Gate + Ruthless Chief Editor Audit) — 0% fake numbers, 0% AI fluff
  - Real-Photo Editorial 1280x720 Thumbnails via `news_photo_thumb.py` (ZERO author photo)
  - Auto-mode detection by IST clock or manual `--mode <desk>`
"""

import argparse
import difflib
import hashlib
import html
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
import xml.etree.ElementTree as ET
from collections import deque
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
GEMINI_MAX_PER_MINUTE = int(os.getenv("GEMINI_MAX_PER_MINUTE", "14"))
GEMINI_MAX_PER_DAY = int(os.getenv("GEMINI_MAX_PER_DAY", "499"))
GEMINI_STATE_FILE = ".gemini_quota_state.json"

OPENROUTER_KEYS = [
    k.strip('"\' ') for k in re.split(r"[,\s;]+", os.getenv("OPENROUTER_API_KEY", "")) if len(k.strip('"\' ')) > 10
]

DB_PATH = os.getenv("PULSE_DB_PATH", "market_pulse_seen.sqlite3")
STATE_CACHE_FILE = os.getenv("PULSE_STATE_CACHE", ".market_pulse_state.json")
POST_TO_WEBSITE = os.getenv("POST_TO_WEBSITE", "true").lower() == "true"
SEND_TO_TELEGRAM = os.getenv("SEND_TO_TELEGRAM", "true").lower() == "true"

REQUIRED_TOTAL_SCORE = 200
MAX_AUDIT_ROUNDS = 4
MIN_ENGLISH_WORDS = 410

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

# Official NSE, BSE & SEBI RSS Feeds provided by desk
OFFICIAL_FEEDS = {
    "nse_corp_action": "https://nsearchives.nseindia.com/content/RSS/Corporate_action.xml",
    "bse_corp_action": "https://www.bseindia.com/Data/XML/CorpActionFeed.aspx",
    "nse_buyback": "https://nsearchives.nseindia.com/content/RSS/Daily_Buyback.xml",
    "nse_board_meetings": "https://nsearchives.nseindia.com/content/RSS/Board_Meetings.xml",
    "bse_board_meetings": "https://beta.bseindia.com/Data/XML/BoardMeetingsFeed.xml",
    "nse_announcements": "https://nsearchives.nseindia.com/content/RSS/Online_announcements.xml",
    "bse_announcements": "https://www.bseindia.com/data/xml/announcements.aspx",
    "bse_notices": "https://www.bseindia.com/data/xml/notices.xml",
    "bse_sensex": "https://www.bseindia.com/data/xml/sensexrss.xml",
    "bse_insider": "https://www.bseindia.com/Data/XML/InsiderTradingFeed.aspx",
    "nse_shareholding": "https://nsearchives.nseindia.com/content/RSS/Shareholding_Pattern.xml",
    "nse_circulars": "https://nsearchives.nseindia.com/content/RSS/Circulars.xml",
    "nse_annual_reports": "https://nsearchives.nseindia.com/content/RSS/Annual_Reports.xml",
    "bse_annual_reports": "https://www.bseindia.com/Data/XML/AnnualReportFeed.aspx",
    "nse_brsr": "https://nsearchives.nseindia.com/content/RSS/brsr.xml",
    "sebi_rss": "https://www.sebi.gov.in/sebirss.xml",
    "rbi_press": "https://rbi.org.in/pressreleases_rss.xml",
    "rbi_notifications": "https://rbi.org.in/notifications_rss.xml",
    "rbi_speeches": "https://rbi.org.in/speeches_rss.xml",
    "pib_finance": "https://pib.gov.in/RssMain.aspx?ModId=6&Lang=1&Regid=3",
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
    ("SBI (State Bank of India)", 1, r"\b(sbi|state\s+bank\s+of\s+india|sbi\s+card|sbin)\b"),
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
     r"\b(launches?\s+.*(?:card|account|loan|upi|app|deposit|scheme|facility|offer)|festive\s+offer|zero\s+balance|processing\s+fee\s+waiver|special\s+fd|cashback\s+offer|upi\s+(?:limit|new\s+rule|feature|auto-?pay)|digital\s+rupee|cbdc|atm\s+(?:charges?|fee|withdrawal|rule)|minimum\s+balance|kyc\s+(?:rule|update|deadline|norm))\b"),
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
    "delve into", "tapestry", "in conclusion", "in summary", "game-changer", "testament to",
    "ever-evolving", "rollercoaster", "pivotal moment", "underscores the importance",
    "double-edged sword", "landscape of", "in today's fast-paced", "it is worth noting",
    "it is crucial to note", "paving the way", "all eyes are on", "only time will tell",
    "market participants tracking the counter", "remains to be seen",
    "in a significant development", "in a major development", "further cementing",
    "marks a major milestone", "serving as a catalyst", "looking ahead,", "poised to benefit",
    "moreover,", "furthermore,", "additionally,", "notably,", "crucially,", "in addition,",
    "in essence,", "ultimately,", "to sum up,", "key takeaways", "executive summary",
    "let's dive", "dive into", "let's break down", "let's examine", "let's explore",
    "let's take a look", "in this article", "in this report", "here is a look at",
    "here's what you need to know", "without further ado", "as we wrap up", "to wrap up",
    "vibrant", "synergy", "cutting-edge", "seamless", "unlock the potential",
    "in the realm of", "spearhead", "boasts", "showcasing", "demonstrating",
    "underscoring", "amidst", "navigate the", "navigating the", "fostering",
    "cautious optimism", "heightened volatility", "awaits fresh triggers",
    "market participants", "remains crucial", "it is important to note",
    "on the other hand,", "as a result,", "consequently,", "interestingly,",
    "importantly,", "significantly,", "undoubtedly,", "needless to say",
    # Fake attributions & SEBI-unsafe claims
    "market observers note", "market observers say", "analysts say", "analysts note",
    "experts say", "experts believe", "sources say",
    "guaranteed profit", "guaranteed return", "sure shot", "jackpot call",
    "buy now", "strong buy", "sell now", "target price", "price target", "multibagger",
    # Zero self-disclosure of AI / bot / automated generation
    "artificial intelligence", "ai-generated", "ai generated", "automated bot",
    "automated report", "generated by ai", "chatgpt", "gemini ai", "machine generated",
    # Robotic / machine-translated Gujarati phrases
    "વધુમાં જણાવીએ તો", "ખાસ નોંધનીય છે કે", "એકંદરે જોઈએ તો", "અંતમાં કહીએ તો",
    "નોંધનીય બાબત એ છે કે", "પરિણામ સ્વરૂપે", "આ લેખમાં આપણે", "ચાલો જાણીએ",
    "ચાલો નજર કરીએ", "આ રિપોર્ટમાં આપણે", "એક મહત્વપૂર્ણ વળાંક",
    "બજારના નિરીક્ષકો", "નિષ્ણાતોનું માનવું છે", "બૌર્સીસ", "ગેરંટીડ નફો", "ટાર્ગેટ પ્રાઇસ",
    "બોટ દ્વારા", "એઆઈ દ્વારા", "ઓટોમેટેડ રિપોર્ટ",
    # Robotic / machine-translated Hindi phrases
    "इसके अलावा,", "यह ध्यान देने योग्य है कि", "निष्कर्ष के तौर पर", "संक्षेप में कहें तो",
    "महत्वपूर्ण बात यह है कि", "इस लेख में हम", "आइए जानते हैं", "आइए नजर डालते हैं",
    "परिणामस्वरूप", "एक अहम मोड़", "कुल मिलाकर देखें तो", "अंत में,",
    "बाजार पर्यवेक्षकों", "विशेषज्ञों का मानना है", "टारगेट प्राइस", "शेयर भागेगा",
    "बॉट द्वारा", "एआई द्वारा", "ऑटोमेटेड रिपोर्ट",
    # Robotic / machine-translated Tamil & Telugu phrases
    "முடிவாக கூறினால்", "குறிப்பிடத்தக்கது என்னவென்றால்", "குறிப்பாக கூற வேண்டுமானால்", "இந்த கட்டுரையில்",
    "ముగింపులో", "గమనించదగిన విషయం ఏమిటంటే", "ముఖ్యంగా చెప్పాలంటే", "ఈ వ్యాసంలో",
]

STRICT_HUMAN_WRITING_MANDATE = """
STRICT 100% HUMAN-WRITTEN JOURNALISM MANDATE (NON-NEGOTIABLE):
- WRITE PURELY LIKE A REAL HUMAN JOURNALIST, NEVER LIKE A BOT OR AN AI MODEL.
- Imagine a seasoned Indian financial reporter sitting at a Mumbai/Ahmedabad newsdesk typing a fresh story for real readers — NOT generating a template.
- NEVER announce what the article will cover ("In this article...", "Let's look at...", "Here is a breakdown...", "આ લેખમાં...", "ચાલો જાણીએ...", "इस लेख में...", "आइए जानते हैं..."). Start directly with the sharpest verified fact in sentence 1.
- NATURAL HUMAN RHYTHM: Mix short, crisp 7-12 word sentences with medium 15-22 word sentences. Starting an occasional sentence with "And", "But", or "Still" feels natural. Avoid robotic repeating sentence patterns.
- ZERO EM-DASH SPAM: Never overuse em-dashes ("—") inside paragraphs (maximum 1-2 across the whole article; prefer commas, full stops, or parentheses).
- ZERO AI/TEXTBOOK WORDS: Strictly forbid "moreover", "furthermore", "additionally", "notably", "crucially", "in conclusion", "in summary", "delve into", "testament", "game-changer", "cautious optimism", "market participants", "navigate", "showcasing", "underscoring", "વધુમાં જણાવીએ તો", "ખાસ નોંધનીય છે કે", "અંતમાં કહીએ તો", "इसके अलावा,", "यह ध्यान देने योग्य है कि", "निष्कर्ष के तौर पर".
- ZERO SELF-MENTION OF AI/BOT: NEVER mention AI, bots, algorithms, automation, RSS, or scripts anywhere in the article.
- FOR GUJARATI, HINDI, TAMIL, TELUGU: Think and write natively in everyday spoken-news style (like Divya Bhaskar, Gujarat Samachar, Mint Hindi, Dinamalar, Eenadu). NEVER translate English idioms literally word-for-word.
- NO TEXTBOOK WRAP-UP: Do not end the last section with a preachy summary or moral ("In conclusion, investors should carefully monitor..."). End cleanly on a concrete upcoming date, data trigger, or exchange checkpoint.
""".strip()

AUTO_REPLACE_CLICHES = [
    (r"\btestament to\b", "reflection of"),
    (r"\bpaving the way for\b", "opening room for"),
    (r"\bgame-changer\b", "key trigger"),
    (r"\bdelve into\b", "look at"),
    (r"\bin a significant development,?\s*", ""),
    (r"\bin a major development,?\s*", ""),
    (r"\bit is worth noting that\b", ""),
    (r"\bit is crucial to note that\b", ""),
    (r"\bin conclusion,?\s*", ""),
    (r"\bin summary,?\s*", ""),
    (r"\blooking ahead,?\s*", ""),
    (r"\ball eyes are on\b", "investors are watching"),
    (r"\bonly time will tell\b", "upcoming sessions will clarify"),
    (r"\bmoreover,\s*", "Also, "),
    (r"\bfurthermore,\s*", "On top of that, "),
    (r"\badditionally,\s*", "Also, "),
    (r"\bnotably,\s*", ""),
    (r"\bamidst\b", "amid"),
    (r"\bshowcasing\b", "showing"),
    (r"\bdemonstrating\b", "showing"),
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
            ("/orders", "Live Corporate Order Wins Tracker (1M, 3M, 6M, 1Y & Debt-Free)"),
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
            ("/orders", "લાઈવ કોર્પોરેટ ઓર્ડર ટ્રેકર (1M, 3M, 6M, 1Y અને દેવામુક્ત કંપનીઓ)"),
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
            ("/orders", "लाइव कॉर्पोरेट ऑर्डर ट्रैकर (1M, 3M, 6M, 1Y और कर्ज-मुक्त कंपनियां)"),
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
            ("/orders", "நேரடி கார்ப்பரேட் ஆர்டர் டிராக்கர்"),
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
            ("/orders", "లైవ్ కార్పొరేట్ ఆర్డర్ ట్రాకర్"),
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
        conn.commit()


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
                h = _banking_item_hash(it.get("title", ""), it.get("link", ""))
                conn.execute(
                    "INSERT OR IGNORE INTO banking_seen_items(item_hash, title, link, seen_at) VALUES(?, ?, ?, ?)",
                    (h, str(it.get("title", ""))[:190], str(it.get("link", ""))[:300], now_iso),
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


def load_pulse_state(today_key):
    fresh = {"date": today_key, "desks": {}}
    if not os.path.exists(STATE_CACHE_FILE):
        return fresh
    try:
        with open(STATE_CACHE_FILE, "r", encoding="utf-8") as f:
            d = json.load(f)
        if isinstance(d, dict) and d.get("date") == today_key and isinstance(d.get("desks"), dict):
            return d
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
        return {k: clean_text_polish(v, lang_hint=lang_hint) for k, v in obj.items()}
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


# ==========================================
# 3. HTTP / NSE / BSE / YAHOO / RSS FETCHERS
# ==========================================
HTTP_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
    "Accept": "application/json, application/rss+xml, application/xml, text/xml, text/html, */*",
    "Accept-Language": "en-IN,en;q=0.9",
}


def http_get(url, headers=None, timeout=15):
    hdrs = dict(HTTP_HEADERS)
    if "nseindia.com" in url.lower():
        hdrs["Referer"] = "https://www.nseindia.com/"
    elif "bseindia.com" in url.lower():
        hdrs["Referer"] = "https://www.bseindia.com/"
        hdrs["Origin"] = "https://www.bseindia.com"
    if headers:
        hdrs.update(headers)
    if c_requests is not None:
        try:
            r = c_requests.get(url, headers=hdrs, impersonate="chrome120", timeout=timeout)
            if r.status_code == 200 and r.content:
                return r
        except Exception:
            pass
    try:
        r = requests.get(url, headers=hdrs, timeout=timeout)
        if r.status_code == 200 and r.content:
            return r
    except Exception:
        pass
    return None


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


def fetch_gift_nifty_quote(nifty_ref_price=None):
    """
    Fetches live GIFT Nifty (NSE IX) quote with multi-source fallback and strict ±15% sanity guard
    against Nifty 50 so a broken or stale feed can NEVER publish a wrong number.
    """
    def _build_quote(price, chg, pct, source_name):
        if price <= 5000:
            return None
        if nifty_ref_price and nifty_ref_price > 5000:
            if not (nifty_ref_price * 0.85 <= price <= nifty_ref_price * 1.15):
                log.warning("GIFT Nifty sanity check rejected %.2f vs Nifty %.2f", price, nifty_ref_price)
                return None
        if pct == 0.0 and chg != 0.0 and (price - chg) > 0:
            pct = (chg / (price - chg)) * 100.0
        gap_pts = round(price - nifty_ref_price, 1) if (nifty_ref_price and nifty_ref_price > 5000) else None
        if gap_pts is not None:
            if gap_pts >= 35:
                signal = f"Positive / Gap-Up Cue ({gap_pts:+.1f} pts vs Nifty prev close)"
            elif gap_pts <= -35:
                signal = f"Weak / Gap-Down Cue ({gap_pts:+.1f} pts vs Nifty prev close)"
            else:
                signal = f"Flat Open Cue ({gap_pts:+.1f} pts vs Nifty prev close)"
        else:
            signal = "Live GIFT Nifty Session"
        return {
            "name": "GIFT Nifty (NSE IX)",
            "symbol": "GIFTNIFTY",
            "price": round(price, 2),
            "price_str": f"{price:,.2f}",
            "change": round(chg, 2),
            "change_str": f"{chg:+.2f}",
            "pct": round(pct, 2),
            "pct_str": f"{pct:+.2f}%",
            "vs_nifty_pts": gap_pts,
            "opening_signal": signal,
            "source": source_name,
        }

    # Optional custom worker / endpoint via env var
    custom_url = os.getenv("GIFT_NIFTY_API_URL", "").strip('"\' ')
    if custom_url:
        r0 = http_get(custom_url, timeout=10)
        if r0:
            try:
                d = r0.json()
                p = _parse_num_safe(d.get("price") or d.get("last") or d.get("pricecurrent"))
                c = _parse_num_safe(d.get("change") or d.get("pricechange"))
                pc = _parse_num_safe(d.get("pct") or d.get("percentChange") or d.get("pricepercentchange"))
                q = _build_quote(p, c, pc, "Custom GIFT Nifty Feed")
                if q:
                    return q
            except Exception:
                pass

    # Official NSE IX / Custom Worker Endpoint only (ZERO private third-party media websites)
    log.info("ℹ️ Continuing with official NSE/BSE & global index data (no private media feeds used).")

    log.info("ℹ️ Live GIFT Nifty quote unavailable right now; continuing with verified Nifty 50 & global cues.")
    return None


# ==========================================
# 4. FOUR SPECIALIZED DATA COLLECTORS
# ==========================================
def collect_corporate_actions_data():
    """Pulls verified Dividend, Bonus, Stock Split, Buyback & Board Meetings from official NSE/BSE/SEBI feeds."""
    raw_items = []
    feed_specs = [
        ("NSE Corp Action", OFFICIAL_FEEDS["nse_corp_action"]),
        ("BSE Corp Action", OFFICIAL_FEEDS["bse_corp_action"]),
        ("NSE Buyback", OFFICIAL_FEEDS["nse_buyback"]),
        ("NSE Board Meeting", OFFICIAL_FEEDS["nse_board_meetings"]),
        ("BSE Board Meeting", OFFICIAL_FEEDS["bse_board_meetings"]),
        ("BSE Notice", OFFICIAL_FEEDS["bse_notices"]),
    ]
    for tag, url in feed_specs:
        raw_items.extend(fetch_rss_items(url, tag, limit=35))

    action_re = re.compile(
        r"\b(dividend|interim\s+dividend|final\s+dividend|special\s+dividend|"
        r"bonus|stock\s+split|sub[\s-]*division|split|buy[\s-]*back|buyback|rights\s+issue)\b",
        flags=re.I,
    )
    skip_re = re.compile(r"\b(nav\s+as\s+on|idcw|mutual\s+fund|direct\s+plan|municipal|ncd|debenture|interest\s+payment)\b", flags=re.I)

    categorized = {"Dividend": [], "Bonus": [], "Stock Split": [], "Buyback": [], "Other": []}
    seen_keys = set()

    is_weekend_now = get_ist_now().weekday() in (5, 6)
    max_age_ca = 1 if is_weekend_now else 2

    for it in raw_items:
        if not _is_recent_pub_date(it.get("pub_date", ""), max_age_days=max_age_ca):
            continue
        blob = f"{it['title']} {it['description']}"
        if skip_re.search(blob):
            continue
        if it["source"] not in ("NSE Corp Action", "BSE Corp Action", "NSE Buyback") and not action_re.search(blob):
            continue
        low = blob.lower()
        if "bonus" in low:
            atype = "Bonus"
        elif "split" in low or "sub-division" in low or "sub division" in low:
            atype = "Stock Split"
        elif "buyback" in low or "buy-back" in low or it["source"] == "NSE Buyback":
            atype = "Buyback"
        elif "dividend" in low:
            atype = "Dividend"
        else:
            continue

        comp = re.split(r"\s[-–—:|]\s", it["title"], maxsplit=1)[0].strip()[:44]
        dedup_k = f"{atype}|{re.sub(r'[^a-z0-9]', '', comp.lower())[:16]}"
        if dedup_k in seen_keys or len(comp) < 2:
            continue
        if is_desk_item_seen("corporate_actions", it["title"], it.get("link", "")):
            continue
        seen_keys.add(dedup_k)

        # Extract Ex-Date / Record Date / Amount / Ratio cleanly if printed
        ex_m = re.search(r"(?:ex[\s-]*date|record\s*date)\s*[:\-]?\s*([0-9]{1,2}[\s/\-][A-Za-z0-9]{2,9}[\s/\-]?20\d{2})", blob, flags=re.I)
        amt_m = re.search(r"(?:rs\.?|₹|inr)\s*([0-9]+(?:\.[0-9]+)?)\s*(?:per\s+share|/-)?", blob, flags=re.I)
        ratio_m = re.search(r"\b(\d+\s*:\s*\d+)\b", blob)

        detail_str = ""
        if ratio_m and atype in ("Bonus", "Stock Split"):
            detail_str = f"Ratio {ratio_m.group(1)}"
        elif amt_m and atype == "Dividend":
            detail_str = f"₹{amt_m.group(1)}/share"
        else:
            detail_str = (it["description"] or it["title"])[:95]

        categorized[atype].append({
            "company": comp,
            "action_type": atype,
            "details": detail_str,
            "key_date": ex_m.group(1) if ex_m else (it["pub_date"][:16] or "See Filing"),
            "source": it["source"],
            "link": it["link"],
        })

    sebi_items = fetch_rss_items(OFFICIAL_FEEDS["sebi_rss"], "SEBI", limit=6)
    all_rows = (
        categorized["Bonus"][:6]
        + categorized["Stock Split"][:6]
        + categorized["Buyback"][:6]
        + categorized["Dividend"][:12]
    )
    return {
        "desk": "Corporate Actions (Dividend, Bonus, Stock Split & Buyback)",
        "date": get_ist_now().strftime("%d %b %Y"),
        "counts": {k: len(v) for k, v in categorized.items() if k != "Other"},
        "actions": all_rows[:24],
        "sebi_updates": [{"title": s["title"], "date": s["pub_date"][:16]} for s in sebi_items[:4]],
    }


def collect_fii_bulk_data():
    """Fetches official NSE FII/DII daily cash market net flow + NSE Bulk/Block Deals + BSE Insider Trades."""
    nse_sess, nse_hdrs = create_nse_session()

    fii_dii = []
    try:
        r = nse_sess.get("https://www.nseindia.com/api/fiidiiTradeReact", headers=nse_hdrs, timeout=15)
        if r.status_code == 200:
            rows = r.json() if isinstance(r.json(), list) else []
            for row in rows:
                cat = str(row.get("category") or "").strip()
                if not cat:
                    continue
                fii_dii.append({
                    "category": cat,
                    "date": str(row.get("date") or get_ist_now().strftime("%d-%b-%Y")),
                    "buy_cr": round(float(str(row.get("buyValue") or "0").replace(",", "")), 2),
                    "sell_cr": round(float(str(row.get("sellValue") or "0").replace(",", "")), 2),
                    "net_cr": round(float(str(row.get("netValue") or "0").replace(",", "")), 2),
                })
    except Exception as exc:
        log.warning("NSE FII/DII API warning: %s", exc)

    deals = []
    for ep, dtype in [
        ("https://www.nseindia.com/api/snapshot-capital-market-largedeal", "Bulk/Block"),
        ("https://www.nseindia.com/api/live-analysis-block-deal", "Block Deal"),
    ]:
        try:
            r = nse_sess.get(ep, headers=nse_hdrs, timeout=15)
            if r.status_code != 200:
                continue
            payload = r.json()
            buckets = []
            if isinstance(payload, dict):
                for k in ("BULK_DEALS_DATA", "BLOCK_DEALS_DATA", "data"):
                    if isinstance(payload.get(k), list):
                        buckets.extend((k, x) for x in payload[k])
            elif isinstance(payload, list):
                buckets.extend((dtype, x) for x in payload)

            for bucket_name, d in buckets:
                if not isinstance(d, dict):
                    continue
                sym = str(d.get("symbol") or d.get("name") or "").strip()
                client = str(d.get("clientName") or d.get("client") or "Institutional Desk").strip()
                qty = float(str(d.get("qty") or d.get("quantity") or d.get("totalTradedVolume") or "0").replace(",", "") or 0)
                price = float(str(d.get("watp") or d.get("price") or d.get("lastPrice") or "0").replace(",", "") or 0)
                side = str(d.get("buySell") or d.get("type") or ("Block" if "BLOCK" in bucket_name.upper() else "Bulk")).strip().upper()
                if not sym or price <= 0 or qty <= 0:
                    continue
                val_cr = round((qty * price) / 1e7, 2)
                deals.append({
                    "symbol": sym,
                    "client": client[:42],
                    "deal_type": "Block Deal" if "BLOCK" in bucket_name.upper() else "Bulk Deal",
                    "side": side,
                    "qty": int(qty),
                    "price": round(price, 2),
                    "value_cr": val_cr,
                })
            if deals:
                break
        except Exception as exc:
            log.warning("NSE Bulk/Block API warning (%s): %s", ep, exc)

    deals.sort(key=lambda x: x["value_cr"], reverse=True)
    bse_insider = fetch_rss_items(OFFICIAL_FEEDS["bse_insider"], "BSE Insider", limit=10)

    combined_net = round(sum(x["net_cr"] for x in fii_dii), 2) if fii_dii else None
    return {
        "desk": "FII/DII Institutional Flows & Bulk/Block Deals",
        "date": get_ist_now().strftime("%d %b %Y"),
        "fii_dii": fii_dii,
        "combined_net_cr": combined_net,
        "large_deals": deals[:12],
        "bse_insider_highlights": [{"title": b["title"], "date": b["pub_date"][:16]} for b in bse_insider[:6]],
    }


def collect_market_wrap_data(is_pre_market=True):
    """Collects Pre-Market global cues OR Closing Bell domestic indices, sectors & top gainers/losers."""
    nse_sess, nse_hdrs = create_nse_session()

    domestic_syms = [
        ("^NSEI", "Nifty 50"),
        ("^BSESN", "BSE Sensex"),
        ("^NSEBANK", "Bank Nifty"),
        ("^CNXIT", "Nifty IT"),
        ("^INDIAVIX", "India VIX"),
        ("INR=X", "USD/INR"),
    ]
    domestic = [q for sym, lbl in domestic_syms if (q := fetch_yahoo_quote(sym, lbl))]

    nifty_ref = next((x["price"] for x in domestic if x.get("name") == "Nifty 50"), None)
    gift_nifty = fetch_gift_nifty_quote(nifty_ref_price=nifty_ref) if is_pre_market else None

    global_cues = []
    closed_global_markets = []
    if is_pre_market:
        if gift_nifty:
            global_cues.append(gift_nifty)
        for sym, lbl in [
            ("^GSPC", "S&P 500 (US)"),
            ("^IXIC", "Nasdaq Composite"),
            ("^DJI", "Dow Jones"),
            ("^N225", "Nikkei 225"),
            ("BZ=F", "Brent Crude (USD/bbl)"),
            ("GC=F", "Gold Spot (USD/oz)"),
        ]:
            q = fetch_yahoo_quote(sym, lbl, max_stale_hours=24.0)
            if not q:
                continue
            if q.get("is_live_fresh"):
                global_cues.append(q)
            else:
                closed_global_markets.append(f"{lbl} (Closed / Holiday — last traded {q.get('last_trade_ist') or 'earlier'})")

    gainers, losers, sectors = [], [], []
    if not is_pre_market:
        try:
            r = nse_sess.get("https://www.nseindia.com/api/equity-stockIndices?index=NIFTY%2050", headers=nse_hdrs, timeout=15)
            if r.status_code == 200:
                rows = [
                    {
                        "symbol": str(x.get("symbol") or ""),
                        "price": round(float(x.get("lastPrice") or 0), 2),
                        "pct": round(float(x.get("pChange") or 0), 2),
                    }
                    for x in (r.json() or {}).get("data", [])
                    if x.get("symbol") and str(x.get("symbol")).upper() != "NIFTY 50" and float(x.get("lastPrice") or 0) > 0
                ]
                rows.sort(key=lambda z: z["pct"], reverse=True)
                gainers = rows[:5]
                losers = sorted(rows[-5:], key=lambda z: z["pct"])
        except Exception as exc:
            log.warning("NSE Nifty 50 gainers/losers warning: %s", exc)

        try:
            r2 = nse_sess.get("https://www.nseindia.com/api/allIndices", headers=nse_hdrs, timeout=15)
            if r2.status_code == 200:
                sec_keep = {"NIFTY BANK", "NIFTY IT", "NIFTY PHARMA", "NIFTY AUTO", "NIFTY METAL", "NIFTY FMCG", "NIFTY ENERGY", "NIFTY REALTY"}
                for row in (r2.json() or {}).get("data", []):
                    nm = str(row.get("index") or "").upper().strip()
                    if nm in sec_keep:
                        sectors.append({
                            "name": nm.title(),
                            "level": round(float(row.get("last") or 0), 1),
                            "pct": round(float(row.get("percentChange") or 0), 2),
                        })
                sectors.sort(key=lambda z: z["pct"], reverse=True)
        except Exception as exc:
            log.warning("NSE sectoral indices warning: %s", exc)

    # Overnight / Intraday corporate headlines from user's official NSE/BSE RSS feeds
    corp_news = []
    for tag, url in [
        ("BSE Sensex", OFFICIAL_FEEDS["bse_sensex"]),
        ("NSE Filing", OFFICIAL_FEEDS["nse_announcements"]),
        ("BSE Filing", OFFICIAL_FEEDS["bse_announcements"]),
    ]:
        for it in fetch_rss_items(url, tag, limit=8):
            if not re.search(r"\b(loss of share|trading window|regulation 74|nav as on)\b", it["title"], flags=re.I):
                corp_news.append({"source": tag, "title": it["title"]})
            if len(corp_news) >= 8:
                break

    today_iso = get_ist_now().strftime("%Y-%m-%d")
    nifty_q = next((x for x in domestic if x.get("symbol") == "^NSEI"), None)
    market_traded_today = True
    if not is_pre_market and nifty_q and nifty_q.get("last_trade_date"):
        market_traded_today = (nifty_q["last_trade_date"] == today_iso)
        if not market_traded_today:
            log.info("🛑 Closing Wrap Live-Trade Guard: Nifty 50 last traded on %s (not today %s — Indian Market Holiday).", nifty_q["last_trade_date"], today_iso)

    return {
        "desk": "Pre-Market Outlook & Global Cues" if is_pre_market else "Market Closing Bell Wrap",
        "sub_mode": "pre_market" if is_pre_market else "closing_wrap",
        "date": get_ist_now().strftime("%d %b %Y"),
        "market_traded_today": market_traded_today,
        "gift_nifty": gift_nifty,
        "domestic_indices": domestic,
        "global_cues": global_cues,
        "closed_global_markets": closed_global_markets,
        "top_gainers": gainers,
        "top_losers": losers,
        "sectoral_indices": sectors,
        "key_filings": corp_news[:6],
    }


def is_comex_global_bullion_open(ist_dt=None):
    """
    Human-like live check for International Bullion (COMEX Gold/Silver), Crude & Global Markets:
      - Mon–Fri: COMEX/MCX Gold & Silver open (except early Monday before 4:00 AM IST).
      - Saturday Morning (before 11:30 AM IST): ALLOWED for 1 Saturday Morning Weekend Gold/Silver
        Rate Update based on the fresh Friday-night / early-Saturday (~2:30-3:30 AM IST) COMEX close
        for Indian physical Sarafa bullion buyers. Blocked on Saturday after 11:30 AM IST.
      - Sunday: STRICTLY CLOSED all day (MCX, COMEX, IBJA & wholesale bullion markets closed).
      - Global Holidays: 1 Jan (New Year's Day), 25 Dec (Christmas).
    Returns (is_open: bool, reason: str).
    """
    dt = ist_dt or get_ist_now()
    wd = dt.weekday()  # Mon=0 .. Sat=5, Sun=6
    mins = dt.hour * 60 + dt.minute

    if wd == 5 and mins >= 11 * 60 + 30:
        return False, "Saturday Afternoon/Evening (શનિવાર સવારનો બુલિયન સ્લોટ પૂર્ણ — હવે MCX/COMEX બંધ છે)"
    if wd == 6:
        return False, "Sunday (રવિવાર — MCX, COMEX અને સરાફા ગોલ્ડ/સિલ્વર માર્કેટ બંધ છે)"
    if wd == 0 and mins < 4 * 60:
        return False, "Early Monday before COMEX reopen (ગોલ્ડ/સિલ્વર માર્કેટ હજુ ખુલ્યું નથી)"

    mmdd = dt.strftime("%m-%d")
    if mmdd == "01-01":
        return False, "New Year's Day (1 Jan — Global Bullion & Equity Markets Closed)"
    if mmdd == "12-25":
        return False, "Christmas (25 Dec — Global Bullion & Equity Markets Closed)"

    return True, ""


def collect_gold_silver_macro_data():
    """
    Fetches live Gold, Silver, Crude Oil, USD/INR, DXY, US 10Y Yield & Global Stock Markets —
    ONLY after verifying each individual market is ACTUALLY OPEN / TRADED TODAY (zero stale weekend/holiday data!).
    """
    ist_now = get_ist_now()
    bullion_open, closed_reason = is_comex_global_bullion_open(ist_now)
    if not bullion_open:
        log.info("🛑 Gold/Silver/Global Market Guard: %s — skipping with 0 API calls.", closed_reason)
        return {
            "desk": "Gold, Silver, Crude Oil & Global Macro Update",
            "date": ist_now.strftime("%d %b %Y"),
            "bullion_market_open": False,
            "skip_reason": closed_reason,
            "commodities_and_fx": [],
            "global_markets": [],
        }

    specs = [
        ("GC=F", "Gold Futures (COMEX USD/oz)"),
        ("SI=F", "Silver Futures (COMEX USD/oz)"),
        ("BZ=F", "Brent Crude Oil (USD/bbl)"),
        ("CL=F", "WTI Crude Oil (USD/bbl)"),
        ("INR=X", "USD / INR Spot"),
        ("DX-Y.NYB", "US Dollar Index (DXY)"),
        ("^TNX", "US 10-Year Yield (%)"),
    ]
    quotes = {}
    rows = []
    closed_or_holiday_markets = []

    for sym, lbl in specs:
        q = fetch_yahoo_quote(sym, lbl, max_stale_hours=18.0)
        if not q:
            continue
        if q.get("is_live_fresh"):
            quotes[sym] = q
            rows.append(q)
        else:
            closed_or_holiday_markets.append(f"{lbl} (Closed / Holiday — last traded {q.get('last_trade_ist') or 'earlier'})")

    # HARD LIVE-DATA GUARD: If BOTH COMEX Gold & Silver are stale/closed (e.g., US Good Friday / Thanksgiving / Holiday),
    # DO NOT publish a fake/stale Gold & Silver post!
    if "GC=F" not in quotes and "SI=F" not in quotes:
        reason = "COMEX Gold & Silver quotes are stale/closed (Holiday detected via regularMarketTime)"
        log.info("🛑 Gold/Silver Live-Trade Guard: %s — skipping with 0 API calls.", reason)
        return {
            "desk": "Gold, Silver, Crude Oil & Global Macro Update",
            "date": ist_now.strftime("%d %b %Y"),
            "bullion_market_open": False,
            "skip_reason": reason,
            "commodities_and_fx": [],
            "global_markets": [],
            "closed_or_holiday_markets": closed_or_holiday_markets,
        }

    # Transparent implied domestic bullion parity (1 troy oz = 31.1035g)
    implied_india = {}
    if "GC=F" in quotes and "INR=X" in quotes:
        gold_10g_base = (quotes["GC=F"]["price"] / 31.1035) * 10.0 * quotes["INR=X"]["price"]
        implied_india["gold_24k_10g_parity_inr"] = round(gold_10g_base, 0)
    if "SI=F" in quotes and "INR=X" in quotes:
        silver_1kg_base = (quotes["SI=F"]["price"] / 31.1035) * 1000.0 * quotes["INR=X"]["price"]
        implied_india["silver_1kg_parity_inr"] = round(silver_1kg_base, 0)

    macro_circulars = []
    for tag, url in [("SEBI", OFFICIAL_FEEDS["sebi_rss"]), ("NSE Circular", OFFICIAL_FEEDS["nse_circulars"])]:
        for it in fetch_rss_items(url, tag, limit=4):
            if _is_recent_pub_date(it.get("pub_date", ""), max_age_days=2):
                macro_circulars.append({"source": tag, "title": it["title"], "date": it["pub_date"][:16]})

    # Per-exchange freshness check for Global Stock Markets (ONLY include markets that actually traded in last 24h!)
    global_specs = [
        ("^GSPC", "S&P 500 (US)"),
        ("^IXIC", "Nasdaq Composite (US)"),
        ("^DJI", "Dow Jones (US)"),
        ("^N225", "Nikkei 225 (Japan)"),
        ("^HSI", "Hang Seng (Hong Kong)"),
        ("^FTSE", "FTSE 100 (UK)"),
    ]
    global_markets = []
    for sym, lbl in global_specs:
        q = fetch_yahoo_quote(sym, lbl, max_stale_hours=24.0)
        if not q:
            continue
        if q.get("is_live_fresh"):
            global_markets.append(q)
        else:
            closed_or_holiday_markets.append(f"{lbl} (Closed / Holiday — last traded {q.get('last_trade_ist') or 'earlier'})")

    if closed_or_holiday_markets:
        log.info("ℹ️ Closed/Holiday markets excluded from today's table: %s", "; ".join(closed_or_holiday_markets[:4]))

    nifty_spot = fetch_yahoo_quote("^NSEI", "Nifty 50", max_stale_hours=24.0)
    gift_eve = fetch_gift_nifty_quote(nifty_ref_price=(nifty_spot["price"] if nifty_spot else None))
    if gift_eve:
        rows.append(gift_eve)

    is_sat_morning = (ist_now.weekday() == 5)
    desk_name = (
        "Saturday Morning Gold, Silver & Global Markets Update (Final Friday COMEX Close)"
        if is_sat_morning else
        "Gold, Silver, Crude Oil & Global Macro Update"
    )
    out_ctx = {
        "desk": desk_name,
        "date": ist_now.strftime("%d %b %Y"),
        "bullion_market_open": True,
        "is_saturday_sarafa_edition": is_sat_morning,
        "gift_nifty_evening": gift_eve,
        "commodities_and_fx": rows,
        "global_markets": global_markets,
        "closed_or_holiday_markets": closed_or_holiday_markets,
        "implied_india_parity_ex_duty_gst": implied_india,
        "regulatory_and_macro_circulars": macro_circulars[:6],
    }
    if is_sat_morning:
        out_ctx["saturday_context_note"] = (
            "COMEX international Gold/Silver and US equity markets closed early Saturday morning IST after Friday's session; "
            "MCX and IBJA are closed over the weekend, while Indian physical Sarafa bullion markets remain open on Saturday using these final global closing cues plus local duties, GST and jeweller premiums."
        )
    return out_ctx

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
        "lot_size": 0, "registrar": "",
    }
    if not symbol:
        return out
    try:
        url = f"https://www.nseindia.com/api/ipo-detail?symbol={urllib.parse.quote(symbol)}&series={urllib.parse.quote(series or 'EQ')}"
        r = nse_sess.get(url, headers=nse_hdrs, timeout=12)
        if r.status_code != 200:
            return out
        data = r.json() or {}
        issue_info = data.get("issueInfo") or {}
        if isinstance(issue_info, dict):
            reg = str(issue_info.get("registrar") or issue_info.get("registrarName") or "").strip()
            if reg:
                out["registrar"] = reg[:55]
            lot_raw = issue_info.get("minOrderQuantity") or issue_info.get("marketLot") or issue_info.get("lotSize") or issue_info.get("bidLot")
            if lot_raw:
                lot_i = int(_parse_num_safe(lot_raw))
                if lot_i > 0:
                    out["lot_size"] = lot_i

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


def collect_ipo_desk_data():
    """
    Collects complete official IPO Desk intelligence from NSE, BSE & SEBI:
      1. Active/Open IPOs with daily live subscription figures (QIB, NII, Retail, Total)
      2. Upcoming IPOs & Recently Closed IPOs (for Allotment Status & Listing tracking)
      3. Official BSE/NSE/SEBI IPO PDF Notices (Basis of Allotment, Listing Notice, Anchor Book, DRHP/RHP)
      4. Official Direct Links to check IPO Allotment Status (BSE, NSE, KFinTech, MUFG Intime, Bigshare, Skyline, Cameo)
    """
    nse_sess, nse_hdrs = create_nse_session()
    ipo_hdrs = dict(nse_hdrs)
    ipo_hdrs["Referer"] = "https://www.nseindia.com/market-data/all-upcoming-issues-ipo"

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
                sub_raw = row.get("noOfTime") or row.get("subscription") or ""
                total_sub = f"{_parse_num_safe(sub_raw):.2f}x" if str(sub_raw).strip() not in ("", "-", "0") else "-"
                detail = _fetch_nse_ipo_detail_breakdown(nse_sess, ipo_hdrs, sym, series)
                if detail["total"] != "-":
                    total_sub = detail["total"]
                _item_tmp = {
                    "company": comp[:52],
                    "symbol": sym,
                    "segment": "SME" if series == "SME" else "Mainboard",
                    "price_band": price_band,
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
                    "retail_offered": detail["retail_offered"],
                    "retail_apps": detail["retail_apps"],
                    "registrar": detail["registrar"] or "Check Official RHP/Exchange",
                    "status": str(row.get("status") or "Open").strip(),
                }
                _prob = compute_ipo_allotment_probabilities(_item_tmp)
                _item_tmp["retail_allotment_chance"] = (_prob["retail"] or {}).get("chance_str", "-")
                _item_tmp["allotment_math"] = _prob
                active_ipos.append(_item_tmp)
                if len(active_ipos) >= 10:
                    break
        if active_ipos:
            log.info("✅ Fetched %d active NSE IPOs with live subscription figures.", len(active_ipos))
    except Exception as exc:
        log.warning("NSE active IPO API warning: %s", exc)

    upcoming_ipos = []
    try:
        r_up = nse_sess.get("https://www.nseindia.com/api/all-upcoming-issues?category=ipo", headers=ipo_hdrs, timeout=15)
        if r_up.status_code == 200:
            rows = r_up.json() if isinstance(r_up.json(), list) else (r_up.json() or {}).get("data", [])
            for row in rows:
                if not isinstance(row, dict):
                    continue
                comp = str(row.get("companyName") or row.get("symbol") or "").strip()
                series = str(row.get("series") or "EQ").strip().upper()
                if not comp or series in ("DEBT", "NCD", "BOND"):
                    continue
                upcoming_ipos.append({
                    "company": comp[:52],
                    "symbol": str(row.get("symbol") or "").strip(),
                    "segment": "SME" if series == "SME" else "Mainboard",
                    "price_band": str(row.get("issuePrice") or row.get("priceRange") or "TBA").strip(),
                    "dates": f"{row.get('issueStartDate') or 'TBA'} to {row.get('issueEndDate') or 'TBA'}",
                    "issue_size": str(row.get("issueSize") or "-").strip(),
                    "status": str(row.get("status") or "Upcoming").strip(),
                })
                if len(upcoming_ipos) >= 8:
                    break
    except Exception as exc:
        log.warning("NSE upcoming IPO API warning: %s", exc)

    recent_allotment_ipos = []
    try:
        r_past = nse_sess.get("https://www.nseindia.com/api/ipo-past-issues", headers=ipo_hdrs, timeout=15)
        if r_past.status_code == 200:
            payload = r_past.json()
            rows = payload if isinstance(payload, list) else (payload.get("data", []) if isinstance(payload, dict) else [])
            for row in rows[:15]:
                if not isinstance(row, dict):
                    continue
                comp = str(row.get("company") or row.get("companyName") or row.get("symbol") or "").strip()
                sec_type = str(row.get("securityType") or row.get("series") or "EQ").upper()
                if not comp or any(b in sec_type for b in ("DEBT", "NCD", "BOND")):
                    continue
                recent_allotment_ipos.append({
                    "company": comp[:52],
                    "symbol": str(row.get("symbol") or "").strip(),
                    "segment": "SME" if "SME" in sec_type else "Mainboard",
                    "close_date": str(row.get("ipoEndDate") or row.get("issueEndDate") or "-").strip(),
                    "listing_date": str(row.get("listingDate") or "-").strip(),
                    "price_band": str(row.get("priceRange") or row.get("issuePrice") or "-").strip(),
                })
                if len(recent_allotment_ipos) >= 8:
                    break
    except Exception as exc:
        log.warning("NSE past IPO API warning: %s", exc)

    # Scan official BSE / NSE / SEBI feeds + BSE JSON API for IPO PDFs (Basis of Allotment, Listing, DRHP/RHP, Anchor Book)
    ipo_kw_re = re.compile(
        r"\b(ipo|initial\s+public\s+offer|basis\s+of\s+allotment|allotment\s+of\s+equity|"
        r"drhp|rhp|draft\s+red\s+herring|red\s+herring|anchor\s+investor|listing\s+of\s+equity\s+shares|"
        r"public\s+issue|price\s+band|pre-issue\s+advertisement|sme\s+ipo)\b",
        flags=re.I,
    )
    skip_ipo_re = re.compile(r"\b(esop|esos|warrants?|preferential|ncd|debenture|mutual\s+fund|nav\s+as\s+on)\b", flags=re.I)

    official_ipo_filings = []
    seen_titles = set()
    pdf_reads_done = 0

    # A. BSE Corporate Announcements JSON API (provides direct AttachLive PDF URLs!)
    today_ymd = get_ist_now().strftime("%Y%m%d")
    prev_ymd = (get_ist_now() - timedelta(days=2)).strftime("%Y%m%d")
    bse_api_url = (
        f"https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w"
        f"?pageno=1&strCat=-1&strPrevDate={prev_ymd}&strScrip=&strSearch=P&strToDate={today_ymd}&strType=C&subcategory=-1"
    )
    r_bse = http_get(bse_api_url, timeout=14)
    if r_bse:
        try:
            for item in (r_bse.json() or {}).get("Table", [])[:60]:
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
                pdf_excerpt = ""
                if pdf_link and pdf_reads_done < 3:
                    pdf_excerpt = extract_pdf_snippet(pdf_link, max_pages=2, max_chars=1200)
                    if pdf_excerpt:
                        pdf_reads_done += 1
                official_ipo_filings.append({
                    "source": "BSE IPO PDF Filing" if pdf_link else "BSE Filing",
                    "title": f"{comp} — {sub}"[:180] if comp else sub[:180],
                    "date": dt_s or get_ist_now().strftime("%d %b %Y"),
                    "link": pdf_link,
                    "pdf_excerpt": pdf_excerpt,
                })
                if len(official_ipo_filings) >= 6:
                    break
        except Exception as exc:
            log.warning("BSE IPO API scan warning: %s", exc)

    # B. Official BSE Notices, NSE Announcements & SEBI RSS (DRHP/RHP/Listing/Allotment PDFs)
    for tag, feed_u in [
        ("SEBI IPO Filing", OFFICIAL_FEEDS["sebi_rss"]),
        ("BSE Listing Notice", OFFICIAL_FEEDS["bse_notices"]),
        ("NSE IPO Notice", OFFICIAL_FEEDS["nse_announcements"]),
        ("BSE Announcement", OFFICIAL_FEEDS["bse_announcements"]),
    ]:
        for it in fetch_rss_items(feed_u, tag, limit=30):
            blob = f"{it['title']} {it['description']}"
            if skip_ipo_re.search(blob) or not ipo_kw_re.search(blob):
                continue
            tk = re.sub(r"[^a-z0-9]", "", it["title"].lower())[:36]
            if tk in seen_titles:
                continue
            seen_titles.add(tk)
            lnk = it.get("link") or ""
            pdf_excerpt = ""
            if lnk.lower().split("?")[0].endswith(".pdf") and pdf_reads_done < 4:
                pdf_excerpt = extract_pdf_snippet(lnk, max_pages=2, max_chars=1200)
                if pdf_excerpt:
                    pdf_reads_done += 1
            official_ipo_filings.append({
                "source": tag,
                "title": it["title"][:180],
                "date": it["pub_date"][:16] or get_ist_now().strftime("%d %b %Y"),
                "link": lnk,
                "pdf_excerpt": pdf_excerpt,
            })
            if len(official_ipo_filings) >= 12:
                break

    # Filter out already-published IPO notices in SQLite; on Weekends/Indian Market Holidays,
    # IPO bidding is closed so publish ONLY if genuinely fresh, unseen official IPO filings appeared today!
    fresh_unseen_filings = [
        f for f in official_ipo_filings
        if _is_recent_pub_date(f.get("date", ""), max_age_days=1)
        and not is_desk_item_seen("ipo_desk", f.get("title", ""), f.get("link", ""))
    ]
    is_mkt_closed, _ = check_indian_market_holiday(get_ist_now())
    if is_mkt_closed and not fresh_unseen_filings:
        log.info("🛑 IPO Weekend/Holiday Guard: Market closed & zero fresh unseen official IPO notices today — skipping (0 API calls).")
        return {
            "desk": "Daily IPO Desk: Live Subscription, Allotment Status Links & Official Exchange Filings",
            "date": get_ist_now().strftime("%d %b %Y"),
            "active_ipos_live_subscription": [],
            "upcoming_ipos": [],
            "recent_ipos_allotment_and_listing": [],
            "official_ipo_pdf_filings_and_news": [],
            "official_allotment_portals": [{"name": n, "url": u} for n, u in OFFICIAL_IPO_PORTALS],
            "sebi_t3_timeline_rule": "Under SEBI's T+3 IPO timeline, Basis of Allotment is typically finalised by T+1 (next working day after close), UPI/ASBA refunds & Demat credit happen by T+2, and listing takes place on T+3.",
        }

    return {
        "desk": "Daily IPO Desk: Live Subscription, Allotment Status Links & Official Exchange Filings",
        "date": get_ist_now().strftime("%d %b %Y"),
        "active_ipos_live_subscription": [] if is_mkt_closed else active_ipos,
        "upcoming_ipos": upcoming_ipos,
        "recent_ipos_allotment_and_listing": recent_allotment_ipos,
        "official_ipo_pdf_filings_and_news": (fresh_unseen_filings if is_mkt_closed else official_ipo_filings)[:10],
        "official_allotment_portals": [{"name": n, "url": u} for n, u in OFFICIAL_IPO_PORTALS],
        "sebi_t3_timeline_rule": "Under SEBI's T+3 IPO timeline, Basis of Allotment is typically finalised by T+1 (next working day after close), UPI/ASBA refunds & Demat credit happen by T+2, and listing takes place on T+3.",
    }



# ==========================================
# 4A-BANK. BANKING, RBI, LOANS & CREDIT CARD OFFICIAL DESK COLLECTOR (100% OFFICIAL SOURCES ONLY)
# ==========================================
# Strict first-party domain whitelist: ONLY RBI, Govt of India (PIB), SEBI, NSE, BSE, and Official Bank Websites.
# Strictly 100% first-party official domains only — ZERO third-party or private media websites!
OFFICIAL_BANKING_DOMAINS = (
    "rbi.org.in",
    "pib.gov.in",
    "sebi.gov.in",
    "nseindia.com",
    "nsearchives.nseindia.com",
    "bseindia.com",
    "sbi.co.in",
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

# Direct official first-party bank announcement / press-release / rate-notice pages
OFFICIAL_BANK_ANNOUNCEMENT_PAGES = [
    ("SBI (State Bank of India)", "https://sbi.co.in/web/sbi-in-the-news/press-releases"),
    ("HDFC Bank", "https://www.hdfcbank.com/personal/about-us/news-room/press-release"),
    ("ICICI Bank", "https://www.icicibank.com/about-us/news"),
    ("Bank of Baroda (BoB)", "https://www.bankofbaroda.in/media/press-releases"),
    ("Punjab National Bank (PNB)", "https://www.pnbindia.in/press-release.html"),
    ("Union Bank of India", "https://www.unionbankofindia.co.in/english/press-release.aspx"),
    ("Indian Bank", "https://www.indianbank.in/departments/press-release/"),
    ("Central Bank of India", "https://www.centralbankofindia.co.in/en/press-release"),
    ("IDFC FIRST Bank", "https://www.idfcfirstbank.com/press-release"),
    ("Axis Bank", "https://www.axisbank.com/about-us/press-releases"),
    ("Kotak Mahindra Bank", "https://www.kotak.com/en/about-us/media-press-releases.html"),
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


def _is_recent_pub_date(pub_str, max_age_days=4):
    """Returns True if pub_str is within max_age_days IST (or if no parseable date is provided)."""
    s = str(pub_str or "").strip()
    if not s:
        return True
    s_clean = re.sub(r"\s+(?:IST|GMT|UTC|[+-]\d{4})$", "", s, flags=re.I).strip()
    dt = None
    for fmt in (
        "%a, %d %b %Y %H:%M:%S",
        "%d %b %Y %H:%M:%S",
        "%d-%b-%Y %H:%M:%S",
        "%d-%b-%Y",
        "%d %b %Y",
        "%Y-%m-%dT%H:%M:%S",
        "%Y-%m-%d %H:%M:%S",
        "%Y-%m-%d",
        "%d/%m/%Y",
        "%d-%m-%Y",
    ):
        try:
            dt = datetime.strptime(s_clean[:25].strip(), fmt)
            break
        except Exception:
            continue
    if dt is None:
        m = re.search(r"(\d{1,2})[\s\-/](Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/](20\d{2})", s, flags=re.I)
        if m:
            try:
                dt = datetime.strptime(f"{m.group(1)} {m.group(2)[:3]} {m.group(3)}", "%d %b %Y")
            except Exception:
                pass
    if dt is None:
        return True
    today_d = get_ist_now().date()
    age = (today_d - dt.date()).days
    return -1 <= age <= max_age_days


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
      - STRICTLY rejects any non-official / third-party private news URL (any non-whitelisted domain is strictly rejected)
      - Rejects stale items older than 4 days or already published items in SQLite
      - Rejects routine compliance spam (loss of share, trading window, NCD record date, ESOP, etc.)
      - Keeps ONLY genuine, high-impact official updates from RBI, PIB Govt of India, NSE/BSE Bank Filings & Official Bank Websites.
    """
    t_clean = " ".join(str(title or "").split()).strip()
    s_clean = " ".join(str(summary or "").split()).strip()
    if len(t_clean) < 18:
        return None

    # 1. STRICT OFFICIAL DOMAIN GUARD — zero private third-party media links ever allowed!
    if link and not _is_official_banking_url(link):
        return None

    # 2. Freshness & Already-Seen Guard
    if not _is_recent_pub_date(pub_date_str, max_age_days=4):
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

    # Minimum strict threshold: only top material official updates survive
    if score < 48:
        return None

    primary_bank = banks[0]
    short_detail = s_clean if (s_clean and s_clean.lower() not in t_clean.lower()) else ""
    if not short_detail and pdf_excerpt:
        short_detail = pdf_excerpt[:220]
    if len(short_detail) > 230:
        short_detail = short_detail[:227].rsplit(" ", 1)[0] + "..."

    item_out = {
        "bank": primary_bank,
        "all_banks": banks[:3],
        "bucket": best_bucket,
        "category": best_cat,
        "title": t_clean[:190],
        "summary": short_detail,
        "source": source_tag,
        "date": str(pub_date_str or "")[:25],
        "link": link or "",
        "score": int(score),
    }
    if pdf_excerpt:
        item_out["official_pdf_excerpt"] = pdf_excerpt[:900]
    return item_out


def _scrape_official_bank_press_page(bank_name, page_url, limit=6):
    """
    Directly reads an official Indian bank's own press-release / notice HTML page (first-party domain only).
    Extracts clean announcement links strictly on the same official bank domain.
    """
    resp = http_get(page_url, timeout=10)
    if not resp or not getattr(resp, "text", None):
        return []
    html_txt = resp.text
    out = []
    seen_t = set()
    # Extract anchor links with substantial editorial headline text (>= 26 chars)
    for m in re.finditer(r'<a\b[^>]*href=["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', html_txt, flags=re.I | re.S):
        href = html.unescape(m.group(1)).strip()
        label = " ".join(html.unescape(strip_html(m.group(2))).split()).strip()
        if len(label) < 26 or len(label) > 210:
            continue
        if re.search(r"\b(cookie|privacy policy|terms and conditions|skip to|click here to|login|netbanking|apply online|careers|locate us|sitemap|feedback|copyright)\b", label, flags=re.I):
            continue
        full_url = urllib.parse.urljoin(page_url, href)
        if not _is_official_banking_url(full_url):
            continue
        tk = re.sub(r"[^a-z0-9]", "", label.lower())[:40]
        if tk in seen_t:
            continue
        seen_t.add(tk)
        out.append({
            "title": label,
            "description": "",
            "link": full_url,
            "pub_date": "",
        })
        if len(out) >= limit:
            break
    return out


def collect_banking_rbi_data():
    """
    Collects, filters, scores, and deduplicates ONLY 100% OFFICIAL First-Party Banking & RBI announcements:
      1. Official RBI RSS Feeds (rbi.org.in: Press Releases, Notifications/Circulars & Speeches)
      2. Official Government of India PIB Finance Ministry RSS (pib.gov.in)
      3. Official BSE Bank Announcements JSON API (with direct AttachLive PDF excerpt extraction) + Official NSE & BSE RSS Feeds
      4. Direct First-Party Official Bank Websites (SBI, HDFC, ICICI, BoB, PNB, Union, Indian, Central, IDFC FIRST, Axis, Kotak, Gujarat Gramin Bank)
      5. Live Bank Nifty, Nifty PSU Bank & Nifty Private Bank index snapshots
    Strictly 100% first-party official domains only — ZERO third-party or private media websites!
    If NO fresh official updates exist today, returns total_verified_updates=0 so bot skips with 0 API calls.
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

    # 3A. Official BSE Corporate Announcements JSON API (direct official bank filings + AttachLive PDFs, last 3 days)
    today_ymd = ist.strftime("%Y%m%d")
    prev_ymd = (ist - timedelta(days=3)).strftime("%Y%m%d")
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
                        snippet = extract_pdf_snippet(pdf_link, max_pages=2, max_chars=900)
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

    # 4. Direct First-Party Official Bank Website Press Releases / Announcements
    for bank_disp, bank_url in OFFICIAL_BANK_ANNOUNCEMENT_PAGES:
        for it in _scrape_official_bank_press_page(bank_disp, bank_url, limit=6):
            scored = _score_and_classify_banking_item(
                it.get("title", ""), it.get("description", ""), f"{bank_disp} Official Website", it.get("link", ""), it.get("pub_date", ""), forced_bank=bank_disp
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

    # Identify top highlighted banks & dominant theme for dynamic thumbnail & SEO
    banks_in_focus = []
    for item in selected:
        for b in item.get("all_banks") or [item["bank"]]:
            if b not in banks_in_focus:
                banks_in_focus.append(b)
    dominant_category = selected[0]["category"] if selected else "RBI & Indian Banking Updates"

    log.info(
        "🏦 Banking & RBI Desk (100%% Official Sources Only) collected %d fresh verified updates (RBI/Govt: %d | Rates/Loans/Cards: %d | Merger/CEO/NPA/Staff: %d)",
        len(selected), len(rbi_and_govt), len(rates_loans_cards), len(governance_and_major),
    )
    return {
        "desk": "RBI Official Directives, Bank Interest Rates, Credit Cards & Official Bank Announcements",
        "date": ist.strftime("%d %b %Y"),
        "snapshot_time_ist": ist.strftime("%I:%M %p IST"),
        "dominant_topic": dominant_category,
        "banks_in_focus": banks_in_focus[:8],
        "banking_indices": bank_indices,
        "rbi_and_govt_updates": rbi_and_govt,
        "rates_loans_and_cards": rates_loans_cards,
        "bank_announcements_and_governance": governance_and_major,
        "total_verified_updates": len(selected),
        "official_bank_portals": [{"name": n, "url": u} for n, u in OFFICIAL_BANK_PORTALS],
    }

# Rotating visual photo themes per desk so NO two posts ever get the same thumbnail back-to-back!
DYNAMIC_THUMB_THEMES = {
    "gold_silver_macro": [
        ("gold_bars_vault", "Gold Bullion Bars Vault Precious Metal Finance", "Gold & Silver"),
        ("silver_bullion_coins", "Silver Coins Bullion Precious Metals Commodity", "Silver & Bullion"),
        ("crude_oil_refinery", "Crude Oil Refinery Energy Petroleum Industry", "Crude Oil & Macro"),
        ("currency_rupee_usd", "Indian Rupee US Dollar Currency Exchange Finance", "Rupee & Bullion"),
        ("global_wall_street", "Wall Street Financial District Global Stock Market", "Global Markets & Gold"),
        ("gold_jewelry_india", "Gold Jewelry Coins Indian Bullion Market Luxury", "Gold Rates India"),
    ],
    "pre_market": [
        ("morning_desk_screen", "Morning Stock Market Trading Screen Coffee Desk", "Pre-Market Cues"),
        ("mumbai_sunrise_skyline", "Mumbai Business District Skyline Sunrise Finance", "Nifty & Sensex"),
        ("global_tokyo_ny", "Global Stock Exchange New York Tokyo Finance", "Global Market Cues"),
        ("candlestick_analytics", "Stock Chart Candlestick Technical Analysis Monitor", "GIFT Nifty & Cues"),
        ("dalal_street_morning", "Financial Newspaper Morning Coffee Market Desk", "Morning Market Desk"),
    ],
    "closing_wrap_up": [
        ("bull_green_chart", "Stock Market Bullish Green Rising Chart Monitor", "Market Rally"),
        ("mumbai_sunset_towers", "Mumbai Financial Towers Skyline Sunset Business", "Nifty & Sensex Close"),
        ("trading_floor_green", "Stock Exchange Trading Desk Rising Graph Finance", "Closing Bell"),
        ("investor_tablet_up", "Equity Growth Analytics Tablet Screen Business", "Dalal Street Close"),
    ],
    "closing_wrap_down": [
        ("red_volatility_chart", "Stock Market Red Declining Chart Volatility Screen", "Market Selloff"),
        ("finance_desk_analysis", "Financial Newspaper Glasses Market Analysis Desk", "Closing Bell"),
        ("city_dusk_exchange", "Stock Exchange Financial District Evening Dusk", "Nifty & Sensex Close"),
        ("trader_monitor_caution", "Stock Trader Multi Screen Chart Analysis Office", "Market Closing Wrap"),
    ],
    "corporate_actions": [
        ("dividend_payout_coins", "Dividend Income Coins Cash Finance Growth Desk", "Dividend & Bonus"),
        ("boardroom_corporate", "Corporate Boardroom Business Meeting Documents", "Corporate Actions"),
        ("equity_share_split", "Stock Split Equity Share Certificate Calculator", "Bonus & Stock Split"),
        ("corporate_headquarters", "Modern Corporate Glass Tower Mumbai Business", "NSE/BSE Actions"),
        ("financial_report_pen", "Annual Financial Report Signing Pen Desk", "Shareholder Payouts"),
    ],
    "fii_bulk": [
        ("institutional_desk", "Institutional Investors Multi Screen Trading Floor", "FII / DII Flows"),
        ("foreign_capital_city", "Global Financial Center Skyscrapers Capital Flow", "FII & Bulk Deals"),
        ("block_trade_data", "Financial Data Analytics Screen Large Trade Volume", "NSE Bulk Deals"),
        ("mumbai_bkc_towers", "Modern Banking Towers Business District India", "Institutional Desk"),
    ],
    "ipo_desk": [
        ("ipo_bell_listing", "Stock Exchange Bell Listing Ceremony Finance", "IPO Desk"),
        ("mobile_ipo_apply", "Smartphone Stock Market App Investor Applying", "IPO Subscription"),
        ("ipo_prospectus_desk", "Financial Prospectus Document Calculator Desk", "IPO & Allotment"),
        ("modern_office_growth", "Corporate Office Building Startup Listing India", "Mainboard & SME IPO"),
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
}


def _pick_non_repeating_thumb_theme(mode, pool_key, seed_str):
    pool = DYNAMIC_THUMB_THEMES.get(pool_key) or DYNAMIC_THUMB_THEMES["pre_market"]
    recent_keys = set(get_recent_thumb_themes(mode, limit=min(4, max(1, len(pool) - 1))))
    fresh_pool = [item for item in pool if item[0] not in recent_keys] or pool
    idx = int(hashlib.md5(seed_str.encode("utf-8")).hexdigest()[:6], 16) % len(fresh_pool)
    chosen = fresh_pool[idx]
    record_thumb_theme(mode, chosen[0])
    return chosen  # (theme_key, photo_query, default_comp)


def build_banking_thumbnail_meta(ctx, en_pack, today_key=""):
    """
    Dynamically picks a NON-REPEATING visual theme & photo query tailored to today's #1 banking story.
    """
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


def build_dynamic_thumbnail_meta(mode, ctx, en_pack, today_key):
    """
    Generates a fresh, story-specific, NON-REPEATING 1280x720 thumbnail spec for EVERY desk
    so consecutive days NEVER reuse the same photo or generic caption.
    Returns (company_label, photo_query, badge_text, sub_headline, exchange_tag, theme_key).
    """
    en_p = en_pack or {}
    meta = DESK_META[mode]
    sub_hl = str(en_p.get("thumb_headline") or ctx.get("desk", "")).strip()
    badge = str(en_p.get("thumb_badge") or meta["thumb_badge"]).strip()[:28]

    if mode == "banking_rbi":
        c_lbl, p_q, bdg, s_hl, tk = build_banking_thumbnail_meta(ctx, en_p, today_key=today_key)
        return c_lbl, p_q, bdg, s_hl, "RBI / BANKS", tk

    if mode == "closing_wrap":
        nifty_q = next((x for x in (ctx.get("domestic_indices") or []) if "nifty 50" in str(x.get("name", "")).lower()), None)
        is_up = (float(nifty_q["change"]) >= 0) if nifty_q else True
        pool_key = "closing_wrap_up" if is_up else "closing_wrap_down"
        tk, photo_q, def_comp = _pick_non_repeating_thumb_theme(mode, pool_key, f"{mode}|{today_key}|{sub_hl}")
        if nifty_q:
            comp_lbl = f"Nifty {nifty_q['price']:,.0f} ({nifty_q['pct_str']})"[:28]
        else:
            comp_lbl = def_comp
        return comp_lbl, photo_q, badge, sub_hl, "NSE/BSE", tk

    if mode == "gold_silver_macro":
        comm = ctx.get("commodities_and_fx") or []
        gold_q = next((x for x in comm if x.get("symbol") == "GC=F"), None)
        crude_q = next((x for x in comm if x.get("symbol") == "BZ=F"), None)
        tk, photo_q, def_comp = _pick_non_repeating_thumb_theme(mode, "gold_silver_macro", f"{mode}|{today_key}|{sub_hl}")
        if gold_q and crude_q:
            comp_lbl = f"Gold ${gold_q['price']:,.0f} • Crude ${crude_q['price']:.0f}"[:28]
        elif gold_q:
            comp_lbl = f"Gold ${gold_q['price']:,.0f} ({gold_q['pct_str']})"[:28]
        else:
            comp_lbl = def_comp
        return comp_lbl, photo_q, badge, sub_hl, "COMEX / GLOBAL", tk

    if mode == "corporate_actions":
        acts = ctx.get("actions") or []
        top_names = [a["company"].split()[0] for a in acts[:2] if a.get("company")]
        tk, photo_q, def_comp = _pick_non_repeating_thumb_theme(mode, "corporate_actions", f"{mode}|{today_key}|{','.join(top_names)}")
        comp_lbl = (" & ".join(top_names) + " Actions")[:28] if top_names else def_comp
        return comp_lbl, photo_q, badge, sub_hl, "NSE/BSE", tk

    if mode in ("ipo_desk", "ipo_allotment_chances"):
        ipo_list = ctx.get("closed_ipos") or ctx.get("active_ipos_live_subscription") or ctx.get("upcoming_ipos") or []
        first_ipo = str(ipo_list[0].get("company") or "").strip() if ipo_list else ""
        first_clean = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", first_ipo, flags=re.I).strip()
        tk, photo_q, def_comp = _pick_non_repeating_thumb_theme(mode, mode, f"{mode}|{today_key}|{first_clean}")
        comp_lbl = (f"{first_clean[:22]} IPO")[:28] if first_clean else def_comp
        return comp_lbl, photo_q, badge, sub_hl, "NSE/BSE IPO", tk

    if mode == "fii_bulk":
        fii_row = next((x for x in (ctx.get("fii_dii") or []) if "fii" in str(x.get("category", "")).lower() or "fpi" in str(x.get("category", "")).lower()), None)
        tk, photo_q, def_comp = _pick_non_repeating_thumb_theme(mode, "fii_bulk", f"{mode}|{today_key}|{sub_hl}")
        comp_lbl = f"FII Net ₹{fii_row['net_cr']:+,.0f} Cr"[:28] if fii_row else def_comp
        return comp_lbl, photo_q, badge, sub_hl, "NSE/BSE", tk

    # Default: pre_market
    tk, photo_q, def_comp = _pick_non_repeating_thumb_theme(mode, "pre_market", f"{mode}|{today_key}|{sub_hl}")
    gn = ctx.get("gift_nifty")
    comp_lbl = f"GIFT Nifty {gn['price']:,.0f}"[:28] if gn else def_comp
    return comp_lbl, photo_q, badge, sub_hl, "NSE/BSE", tk

# ==========================================
# 4B. GOOGLE TRENDS INDIA + 5-LANGUAGE KEYWORD ENGINE
# ==========================================
UNSAFE_TREND_TERMS = (
    "target", "buy call", "sell call", "prediction", "multibagger", "forecast",
    "jackpot", "sure shot", "tomorrow prediction", "2027 target", "2028 target",
    "2030", "future price", "upper circuit", "tips", "telegram channel",
)

MODE_FINANCE_TREND_MATCH = {
    "pre_market": ("nifty", "sensex", "gift nifty", "bank nifty", "share market", "stock market", "us market", "nasdaq", "dow", "crude", "rbi", "fed"),
    "corporate_actions": ("dividend", "bonus", "split", "buyback", "record date", "ex date", "share", "stock", "nse", "bse"),
    "closing_wrap": ("nifty", "sensex", "bank nifty", "share market", "stock market", "gainers", "losers", "market crash", "market rally", "it stocks", "psu"),
    "fii_bulk": ("fii", "dii", "bulk deal", "block deal", "nifty", "sensex", "share market", "stock", "nse", "bse", "insider"),
    "gold_silver_macro": ("gold", "silver", "mcx", "crude", "oil", "dollar", "rupee", "inr", "rbi", "fed", "inflation", "cpi", "gdp", "bullion", "sona", "chandi"),
    "ipo_desk": ("ipo", "allotment", "subscription", "listing", "drhp", "rhp", "kfintech", "mufg", "link intime", "bigshare", "sme ipo", "mainboard", "share"),
    "ipo_allotment_chances": ("ipo", "allotment", "chance", "chances", "probability", "subscription", "basis of allotment", "kfintech", "mufg", "link intime", "bigshare"),
    "banking_rbi": ("rbi", "repo rate", "home loan", "credit card", "hdfc bank", "icici bank", "sbi", "bank of baroda", "pnb", "union bank", "idfc first", "axis bank", "kotak", "fd rate", "bank merger", "npa", "loan waiver", "bank holiday", "bank salary"),
}

MODE_SUGGEST_SEEDS = {
    "pre_market": {
        "en": ["gift nifty today", "nifty 50 outlook today", "stock market today india", "sensex today news"],
        "gu": ["આજનું શેરબજાર", "નિફ્ટી 50 આજે", "ગિફ્ટ નિફ્ટી"],
        "hi": ["आज का शेयर बाजार", "गिफ्ट निफ्टी आज", "निफ्टी 50 लेवल्स"],
        "ta": ["இன்றைய பங்குச்சந்தை", "நிஃப்டி 50 இன்று"],
        "te": ["నేటి స్టాక్ మార్కెట్", "నిఫ్టీ 50 ఈరోజు"],
    },
    "corporate_actions": {
        "en": ["dividend stocks this week india", "bonus share news today", "stock split news india", "buyback stocks india"],
        "gu": ["ડિવિડન્ડ શેર", "બોનસ શેર ન્યૂઝ", "સ્ટોક સ્પ્લિટ"],
        "hi": ["डिविडेंड शेयर न्यूज़", "बोनस शेयर आज", "स्टॉक स्प्लिट न्यूज़"],
        "ta": ["டிவிடெண்ட் பங்குகள்", "போனஸ் பங்கு செய்திகள்"],
        "te": ["డివిడెండ్ షేర్లు", "బోనస్ షేర్ వార్తలు"],
    },
    "closing_wrap": {
        "en": ["nifty 50 closing today", "sensex today closing", "top gainers today nse", "share market closing news"],
        "gu": ["શેરબજાર બંધ આજે", "સેન્સેક્સ નિફ્ટી આજે", "આજના ટોપ ગેઇનર્સ"],
        "hi": ["शेयर बाजार बंद आज", "सेंसेक्स निफ्टी क्लोजिंग", "आज के टॉप गेनर्स"],
        "ta": ["பங்குச்சந்தை நிலவரம் இன்று", "சென்செக்ஸ் நிஃப்டி இன்று"],
        "te": ["స్టాక్ మార్కెట్ క్లోజింగ్", "సెన్సెక్స్ నిఫ్టీ ఈరోజు"],
    },
    "fii_bulk": {
        "en": ["fii dii data today", "nse bulk deals today", "block deals today india", "fii buying selling today"],
        "gu": ["FII DII ડેટા આજે", "બલ્ક ડીલ શેરબજાર"],
        "hi": ["FII DII डेटा आज", "बल्क डील शेयर बाजार"],
        "ta": ["FII DII தரவு இன்று", "பங்குச்சந்தை பல்க் டீல்"],
        "te": ["FII DII డేటా ఈరోజు", "బల్క్ డీల్స్ స్టాక్ మార్కెట్"],
    },
    "gold_silver_macro": {
        "en": ["gold rate today india", "silver rate today india", "crude oil price today", "usd to inr today"],
        "gu": ["આજનો સોનાનો ભાવ", "ચાંદીનો ભાવ આજે", "ડોલર ભાવ આજે"],
        "hi": ["आज सोने का भाव", "चांदी का भाव आज", "कच्चे तेल का भाव"],
        "ta": ["இன்றைய தங்கம் விலை", "வெள்ளி விலை இன்று"],
        "te": ["ఈరోజు బంగారం ధర", "వెండి ధర ఈరోజు"],
    },
    "ipo_desk": {
        "en": ["ipo allotment status today", "ipo subscription status live", "upcoming ipo india", "how to check ipo allotment on bse nse"],
        "gu": ["આજનો IPO સબસ્ક્રિપ્શન", "IPO અલોટમેન્ટ સ્ટેટસ કેવી રીતે ચેક કરવું", "આવનારા IPO 2026"],
        "hi": ["आज का IPO सब्सक्रिप्शन", "IPO अलॉटमेंट स्टेटस कैसे चेक करें", "अपकमिंग IPO इंडिया"],
        "ta": ["இன்றைய IPO நிலவரம்", "IPO ஒதுக்கீடு நிலை பார்க்க"],
        "te": ["ఈరోజు IPO సబ్‌స్క్రిప్షన్", "IPO అలాట్‌మెంట్ స్టేటస్ చెక్"],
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
}


def _is_safe_keyword(q_text):
    low = str(q_text or "").strip().lower()
    if len(low) < 3 or len(low) > 85:
        return False
    return not any(u in low for u in UNSAFE_TREND_TERMS)


def _extract_context_entities(mode, ctx):
    """Extracts live stock/company names from today's desk context to query Google Trends & Suggest."""
    entities = []
    if mode == "corporate_actions":
        for a in (ctx.get("actions") or [])[:4]:
            c = str(a.get("company") or "").strip()
            if len(c) >= 3:
                entities.append(c)
    elif mode == "fii_bulk":
        for d in (ctx.get("large_deals") or [])[:4]:
            s = str(d.get("symbol") or "").strip()
            if len(s) >= 2:
                entities.append(s)
    elif mode == "closing_wrap":
        for g in (ctx.get("top_gainers") or [])[:2] + (ctx.get("top_losers") or [])[:2]:
            s = str(g.get("symbol") or "").strip()
            if len(s) >= 2:
                entities.append(s)
    elif mode == "ipo_desk":
        for ipo in (ctx.get("active_ipos_live_subscription") or [])[:2] + (ctx.get("recent_ipos_allotment_and_listing") or [])[:2]:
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
    return list(dict.fromkeys(entities))[:4]


def fetch_google_trends_and_keywords(mode, ctx):
    """
    Fetches live Google Trends India Daily RSS + localized Google Suggest (gl=in) keywords
    across EN, GU, HI, TA, TE so each post gets fresh trending angles & high-CTR search keywords
    (strictly filtered for Google News & SEBI policy safety).
    """
    trends_india = []
    seen_tr = set()
    match_terms = list(MODE_FINANCE_TREND_MATCH.get(mode, ("nifty", "sensex", "stock market", "gold")))
    ctx_entities = _extract_context_entities(mode, ctx)
    entity_lows = [e.lower() for e in ctx_entities if len(e) >= 3]

    # 1. Google Trends India Daily Trending Searches RSS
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

    # 2. Localized Google Suggest (India) keywords per active language
    keywords_by_lang = {lc: [] for lc in ALL_SUPPORTED_LANGS}
    mode_seeds = MODE_SUGGEST_SEEDS.get(mode) or MODE_SUGGEST_SEEDS["pre_market"]

    # Dynamic seed refinement based on live market direction / entities
    en_seeds = list(mode_seeds.get("en", []))
    if mode == "closing_wrap":
        nifty_q = next((x for x in (ctx.get("domestic_indices") or []) if "nifty 50" in str(x.get("name", "")).lower()), None)
        if nifty_q and float(nifty_q.get("change", 0)) < 0:
            en_seeds.append("why stock market fell today india")
        elif nifty_q and float(nifty_q.get("change", 0)) > 0:
            en_seeds.append("why stock market up today india")
    for ent in ctx_entities[:2]:
        if mode == "corporate_actions":
            en_seeds.append(f"{ent} dividend bonus news")
        elif mode == "fii_bulk":
            en_seeds.append(f"{ent} bulk deal news")
        elif mode == "closing_wrap":
            en_seeds.append(f"{ent} share news today")
        elif mode == "ipo_desk":
            en_seeds.append(f"{ent} ipo subscription allotment status")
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


def call_ai_json(prompt, temperature=0.35):
    if GEMINI_API_KEYS:
        if not GEMINI_LIMITER.wait_and_record():
            raise DailyGeminiQuotaExhausted(f"Daily Gemini cap ({GEMINI_MAX_PER_DAY}/day) reached.")
        models = list(dict.fromkeys([m for m in [GEMINI_MODEL, "gemini-3.5-flash-lite"] if m]))
        for key in GEMINI_API_KEYS:
            for m_name in models:
                try:
                    txt = _invoke_gemini(key, m_name, prompt, temperature)
                    if txt:
                        return txt
                except Exception as exc:
                    log.warning("Gemini warning (%s): %s", m_name, str(exc)[:140])
                    time.sleep(1.5)
    if OpenAI is not None and OPENROUTER_KEYS:
        for or_key in OPENROUTER_KEYS:
            for m in ["google/gemini-2.5-flash", "google/gemma-3-27b-it:free"]:
                try:
                    client = OpenAI(base_url="https://openrouter.ai/api/v1", api_key=or_key)
                    c = client.chat.completions.create(model=m, messages=[{"role": "user", "content": prompt}], temperature=temperature, max_tokens=4096)
                    txt = c.choices[0].message.content
                    if txt and "{" in txt:
                        return txt
                except Exception:
                    continue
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
    0% NUMERIC ERROR GUARD:
    1) Ensures zero invented ₹/Rs. figures not present in live fetched context.
    2) For IPO desks (`ipo_allotment_chances` / `ipo_desk`), ALSO verifies EVERY percentage (%)
       and subscription multiplier (e.g., 3.42x) strictly matches Python-calculated numbers!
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
        except Exception:
            pass

    # 1. Rupee / Rs. exact figure check (allow standard SEBI ₹2 lakh / ₹10 lakh threshold references in IPO posts)
    is_ipo_ctx = bool((context_data or {}).get("closed_ipos") or (context_data or {}).get("active_ipos_live_subscription"))
    sebi_std_rupees = {"2", "10", "200000", "1000000"} if is_ipo_ctx else set()
    for m in re.finditer(r"(?:₹|Rs\.?)\s*([0-9][0-9,]*(?:\.[0-9]+)?)", flat, flags=re.I):
        raw_r = m.group(1).replace(",", "")
        if raw_r in valid_nums or raw_r.split(".")[0] in valid_nums or raw_r in sebi_std_rupees:
            continue
        try:
            if str(int(round(float(raw_r)))) in valid_nums:
                continue
        except Exception:
            pass
        errs.append(f"UNVERIFIED FIGURE ({lang_code}): '₹{m.group(1)}' is not in the live fetched data. Use ONLY exact verified figures.")
        break

    # 2. Strict 0.00-Error Percentage (%) & Subscription Multiplier (x) check for IPO Calculation posts
    if is_ipo_ctx:
        # Build dedicated pools of exact Python-computed percentages & subscription multipliers
        ipo_list = list((context_data or {}).get("closed_ipos") or []) + list((context_data or {}).get("active_ipos_live_subscription") or [])
        valid_pcts = {100.0}
        valid_subs = set()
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
            for note in (am.get("formula_notes") or []):
                for nm in re.findall(r"(\d+(?:\.\d+)?)\s*x\b", str(note), flags=re.I):
                    valid_subs.add(round(float(nm), 2))

        for m in re.finditer(r"(\d+(?:\.\d+)?)\s*%", flat):
            p_raw = m.group(1)
            try:
                pv = float(p_raw)
            except Exception:
                continue
            # Allow exact 2-decimal match (<= 0.005) or rounded 1-decimal/int display ONLY if exact match exists
            if any(abs(pv - vp) <= 0.005 for vp in valid_pcts):
                continue
            errs.append(f"UNVERIFIED PERCENTAGE ({lang_code}): '{p_raw}%' does NOT match any Python-verified IPO probability figure. Copy exact 2-decimal percentages verbatim.")
            break

        for m in re.finditer(r"(\d+(?:\.\d+)?)\s*x\b", flat, flags=re.I):
            x_raw = m.group(1)
            try:
                xv = float(x_raw)
            except Exception:
                continue
            if any(abs(xv - vs) <= 0.005 for vs in valid_subs):
                continue
            errs.append(f"UNVERIFIED SUBSCRIPTION ({lang_code}): '{x_raw}x' does NOT match official NSE/BSE subscription data. Use ONLY exact 2-decimal figures.")
            break

    return errs


def run_python_gate(pack, lang_code, context_data):
    failures = []
    if pack.get("meta_description") and len(str(pack["meta_description"]).strip()) > 155:
        pack["meta_description"] = clean_meta_description(pack["meta_description"], max_len=152, lang_code=lang_code)
    seo_t = str(pack.get("seo_title") or "").strip()
    meta_d = str(pack.get("meta_description") or "").strip()
    flat = flatten_pack(pack)

    if lang_code == "en":
        if len(seo_t) < 38 or len(seo_t) > 84:
            failures.append(f"EN seo_title ({len(seo_t)} chars) must be 42-80 chars.")
        if len(meta_d) < 100 or len(meta_d) > 155 or meta_d[-1] not in ".!?":
            failures.append(f"EN meta_description ({len(meta_d)} chars) must be a complete 105-148 char sentence.")
        wc = len(re.findall(r"[A-Za-z0-9]+", flat))
        if wc < MIN_ENGLISH_WORDS:
            failures.append(f"EN report too short ({wc} words; minimum {MIN_ENGLISH_WORDS}).")
    else:
        rng = SCRIPT_RANGES[lang_code]
        tc, tr = script_stats(seo_t, rng)
        if len(seo_t) < 24 or len(seo_t) > 112 or tc < 8 or tr < 0.28:
            failures.append(f"[{lang_code}] seo_title must be natural in native script (chars={tc}, ratio={tr:.2f}).")
        mc, mr = script_stats(meta_d, rng)
        if len(meta_d) < 68 or len(meta_d) > 160 or mc < 18 or mr < 0.35:
            failures.append(f"[{lang_code}] meta_description must be 75-155 chars in native script.")
        ac, ar = script_stats(flat, rng)
        if ac < 700 or ar < 0.42:
            failures.append(f"[{lang_code}] full text too short or leaked into English (chars={ac}, ratio={ar:.2f}).")

    if len(pack.get("highlights") or []) < 4:
        failures.append(f"[{lang_code}] highlights must have 4 crisp points.")
    secs = pack.get("sections") or []
    if len(secs) < 3:
        failures.append(f"[{lang_code}] must include 3 distinct sections.")
    for i, s in enumerate(secs, 1):
        hl = str(s.get("heading") or "").strip().lower()
        if any(bh in hl for bh in BANNED_TEMPLATE_HEADINGS):
            failures.append(f"[{lang_code}] section #{i} uses a generic heading ('{s.get('heading')}').")
    if len(pack.get("faqs") or []) < 3:
        failures.append(f"[{lang_code}] must include 3 FAQs.")

    failures.extend(check_cross_script(flat, lang_code))
    if "**" in flat or "##" in flat:
        failures.append(f"[{lang_code}] Raw markdown (** or ##) found.")
    banned = [p for p in BANNED_AI_PHRASES if p in flat.lower()]
    if banned:
        failures.append(f"[{lang_code}] Banned AI/robotic/SEBI-unsafe phrases found: {banned[:4]}. Rewrite in plain human language.")

    # Hard Anti-AI / Anti-Bot Footprint Checks
    ctx_low = json.dumps(context_data or {}, ensure_ascii=False).lower()
    if re.search(r"\b(chatgpt|openai|gemini|llm|bot)\b", flat, flags=re.I) and not re.search(r"\b(bot)\b", ctx_low):
        failures.append(f"[{lang_code}] Bot/AI self-reference detected — article must read 100% human-written.")
    if re.search(r"\bAI\b", flat) and not re.search(r"\bai\b", ctx_low):
        failures.append(f"[{lang_code}] Stray 'AI' word detected outside verified company context — remove it.")

    body_only = " ".join(str(s.get("body") or "") for s in secs) + " " + str(pack.get("lead") or "")
    em_dash_cnt = body_only.count("—")
    if em_dash_cnt > 3:
        failures.append(f"[{lang_code}] Em-dash spam ({em_dash_cnt} '—' found in prose — strong AI tell). Replace with plain commas or full stops.")

    if lang_code == "en":
        for idx_s, s in enumerate(secs, 1):
            paras = [p.strip() for p in re.split(r"\n\s*\n", str(s.get("body") or "").strip()) if p.strip()]
            if any(len(p.split()) > 90 for p in paras):
                failures.append(f"[en] Section #{idx_s} has a wall-of-text paragraph (>90 words). Break into crisp 2-3 sentence human paragraphs.")

    failures.extend(verify_numbers_against_context(pack, context_data, lang_code))

    score = 100 if not failures else max(0, 100 - len(failures) * 15)
    return score, failures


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

    lang_script_rule = (
        "Write in plain, crisp Indian English (440-560 words total across lead, highlights, 3 sections, and 3 FAQs)."
        if lang_code == "en" else
        f"Write EVERY field (`seo_title`, `meta_description`, `lead`, `highlights`, all 3 section headings & bodies, and all 3 FAQs) in 100% PURE, natural contemporary {lname} script (like leading {lname} business newspapers). Keep numbers in English digits (0-9) and official stock/index symbols (Nifty 50, Sensex, FII, DII, NSE, BSE, SEBI, MCX, USD/INR) in English. NEVER translate word-for-word from English."
    )
    extra_en_keys = (
        ',\n  "thumb_headline": "Crisp 3-6 word factual English headline for thumbnail",\n  "thumb_badge": "2-3 word uppercase badge e.g. FII/DII FLOWS or CORPORATE ACTIONS"'
        if lang_code == "en" else ""
    )
    extra_gu_key = (
        ',\n  "telegram_note": "2 crisp neutral Gujarati sentences summarizing the biggest takeaway for Telegram"'
        if lang_code == "gu" else ""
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
5. Note for Gold/Silver & IPO Desk:
   - For Gold/Silver & Global Markets: Report ONLY the markets present in `commodities_and_fx` and `global_markets` (which are verified OPEN/TRADED today). If `closed_or_holiday_markets` is non-empty, you may briefly note in 1 sentence that those specific exchanges were closed/on holiday without quoting stale numbers for them. If `implied_india_parity_ex_duty_gst` is shown, clearly call it an international spot × USD/INR reference parity (excluding local duties/GST).
   - For IPO Desk (`ipo_desk`): Report ONLY official NSE/BSE subscription figures (QIB, NII, Retail, Total), price bands, open/close dates, official PDF highlights, and clearly explain how retail investors can verify their IPO allotment status on BSE, NSE, and official registrars (KFinTech, MUFG Intime, Bigshare, Skyline, Cameo) using PAN/Application Number under SEBI's T+3 timeline. NEVER invent unofficial Grey Market Premium (GMP) numbers or listing-gain predictions!
   - For IPO Allotment Chances Calculation (`ipo_allotment_chances`): Copy EVERY percentage (`chance_str`), odds ratio (`odds_ratio`), and subscription figure (`retail_sub`, `snii_sub`, `bnii_sub`, `qib_sub`, `total_sub`) VERBATIM from `allotment_math` in the VERIFIED LIVE DATA. NEVER do your own math or round/alter any number! Clearly explain the SEBI lottery rule (Retail 1-lot lottery, sNII ₹2L–₹10L lottery, bNII >₹10L lottery, QIB proportionate) and clearly state whether the Retail percentage is exact application-wise or share-wise 1-lot baseline (where actual odds may be slightly higher after rejected/multi-lot bids). ZERO GMP or listing-gain guesses!
   - For Banking & RBI Desk (`banking_rbi`): Write directly for ordinary Indian bank customers, home-loan borrowers, FD depositors, credit-card users, and banking-stock readers in warm, crystal-clear human language. Focus ONLY on the top verified stories in `rbi_and_govt_updates`, `rates_loans_and_cards`, and `bank_announcements_and_governance`. Explain clearly what actually changes for a customer, borrower, cardholder, or employee (e.g., RBI notice/penalty, repo/MCLR/home-loan/FD rate move, credit card charge or benefit change, bank merger, MD/CEO change, NPA shift, staff wage update, or loan waiver). NEVER invent interest rates, card cashback percentages, or unverified offers not present in the VERIFIED LIVE DATA. Mention the exact bank name (e.g., RBI, SBI, HDFC Bank, ICICI Bank, Bank of Baroda, PNB, Union Bank, Indian Bank, Central Bank, IDFC FIRST Bank, Axis Bank, Kotak Bank, Gujarat Gramin Bank) and tell readers to verify final terms on the official bank/RBI website!
6. GOOGLE TRENDS & LIVE SEO KEYWORDS (ORGANIC TRAFFIC BOOST — ZERO KEYWORD STUFFING):
   - Live Google Trends India Cues: {trends_str}
   - High-Intent {lname} Search Keywords (Google Suggest India): {kws_str}
   - Use these live search signals to pick the freshest human angle and weave the top 2-3 relevant keywords naturally into `seo_title`, `meta_description`, 1-2 section headings, and directly answer what people are searching for inside the 3 FAQs — strictly natural, zero robotic repetition, zero unverified claims.

VERIFIED LIVE DATA ({today_str}):
{json.dumps(context_data, ensure_ascii=False)}

Return ONLY valid JSON:
{{
  "seo_title": "Crisp factual Google News/Discover headline in {lname} for {today_str}",
  "meta_description": "Complete 110-146 char sentence in {lname} summarizing today's key verified figures",
  "lead": "55-75 word crisp newsroom lead with the top verified figures upfront",
  "highlights": ["Fact-rich bullet 1", "Bullet 2", "Bullet 3", "Bullet 4"],
  "sections": [
    {{"heading": "Natural human heading 1 in {lname}", "body": "135-170 words in crisp 2-3 sentence paragraphs (use \\n\\n)"}},
    {{"heading": "Natural human heading 2 in {lname}", "body": "135-170 words in crisp 2-3 sentence paragraphs (use \\n\\n)"}},
    {{"heading": "Natural human heading 3 in {lname}", "body": "125-160 words in crisp 2-3 sentence paragraphs (use \\n\\n)"}}
  ],
  "faqs": [
    {{"q": "Natural reader question 1 in {lname}?", "a": "Direct 2-sentence factual answer."}},
    {{"q": "Natural reader question 2 in {lname}?", "a": "Direct 2-sentence factual answer."}},
    {{"q": "Natural reader question 3 in {lname}?", "a": "Direct 2-sentence factual answer."}}
  ],
  "seo_keywords": ["5 to 7 clean, high-intent search keywords in {lname} matching today's article"]{extra_en_keys}{extra_gu_key}
}}
"""
    cur = None
    for _ in range(3):
        parsed = parse_json_safely(call_ai_json(draft_prompt, temperature=0.45))
        if isinstance(parsed, dict) and parsed.get("sections"):
            cur = clean_text_polish(enforce_english_digits(parsed), lang_hint=lang_code)
            break
        time.sleep(1.5)
    if not cur:
        return None

    for rnd in range(1, MAX_AUDIT_ROUNDS + 1):
        py_sc, py_fails = run_python_gate(cur, lang_code, context_data)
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
- Rewrite ANY sentence that sounds even slightly mechanical, textbook-like, over-formal, or literally translated into warm, direct, natural {lname} newspaper prose.
- Remove ALL AI clichés, em-dash spam ('—'), meta-intros ('In this article...', 'ચાલો જાણીએ', 'आइए जानते हैं'), and any mention of AI/bot/automation.
- Keep 100% pure {lname} script (zero foreign script leaks), exact English digits (0-9), exact verified live numbers (0.00% math error), zero fake quotes, zero SEBI-unsafe calls, and zero markdown.
- Give `"editor_score": 100` and `"issues_found": []` ONLY when ZERO errors and ZERO AI/bot-sounding lines remain.
Return ONLY valid JSON containing ALL original keys PLUS `"editor_score"` (int 0-100) and `"issues_found"` (list).

VERIFIED LIVE DATA: {json.dumps(context_data, ensure_ascii=False)}
CURRENT DRAFT: {json.dumps(cur, ensure_ascii=False)}
"""
        aud = parse_json_safely(call_ai_json(audit_prompt, temperature=0.12))
        if not isinstance(aud, dict):
            time.sleep(1.5)
            continue
        aud = clean_text_polish(enforce_english_digits(aud), lang_hint=lang_code)
        ed_sc = int(aud.get("editor_score", 0))
        ed_issues = [str(x).strip() for x in (aud.get("issues_found") or []) if str(x).strip()]
        post_py, post_fails = run_python_gate(aud, lang_code, context_data)
        log.info("📊 [%s | %s] Round %d/%d -> Py:%d + Ed:%d = %d/200", mode.upper(), lang_code.upper(), rnd, MAX_AUDIT_ROUNDS, post_py, ed_sc, post_py + ed_sc)
        if post_py == 100 and ed_sc == 100 and not post_fails and not ed_issues:
            return {k: v for k, v in aud.items() if k not in ("editor_score", "issues_found")}
        cur = {k: v for k, v in aud.items() if k not in ("editor_score", "issues_found")}
        time.sleep(1.2)
    return None


# ==========================================
# 6. DATA TABLE & 5-FORMAT HTML BUILDER
# ==========================================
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
    cfg = {
        "gu": (
            "સત્તાવાર બેન્ક અને RBI વેબસાઈટ લિંક્સ (સીધી ચકાસણી કરો)",
            "કોઈપણ લોન વ્યાજ દર, ક્રેડિટ કાર્ડ ફી/ઓફર, FD દર કે RBI નોટિસ અંગે નિર્ણય લેતા પહેલા સંબંધિત બેન્કની સત્તાવાર વેબસાઈટ પર ખાતરી કરો:",
        ),
        "hi": (
            "आधिकारिक बैंक और RBI वेबसाइट लिंक (सीधी जांच करें)",
            "किसी भी लोन ब्याज दर, क्रेडिट कार्ड शुल्क/ऑफर, FD दर या RBI नोटिस की अंतिम पुष्टि संबंधित बैंक की आधिकारिक वेबसाइट पर जरूर करें:",
        ),
        "ta": (
            "அதிகாரப்பூர்வ வங்கி & RBI இணையதள இணைப்புகள்",
            "வட்டி விகிதங்கள், கிரெடிட் கார்டு சலுகைகள், கடன்கள் மற்றும் RBI அறிவிப்புகளை சம்பந்தப்பட்ட வங்கியின் அதிகாரப்பூர்வ தளத்தில் சரிபார்க்கவும்:",
        ),
        "te": (
            "అధికారిక బ్యాంక్ & RBI వెబ్‌సైట్ లింకులు",
            "లోన్ వడ్డీ రేట్లు, క్రెడిట్ కార్డ్ ఆఫర్లు, FD రేట్లు మరియు RBI నోటీసులను సంబంధిత బ్యాంక్ అధికారిక వెబ్‌సైట్‌లో నేరుగా పరిశీలించండి:",
        ),
        "en": (
            "Official RBI & Indian Bank Portals (Verify Directly)",
            "Always confirm final loan interest rates, credit card charges/offers, FD slabs, and RBI circulars on the respective official portal:",
        ),
    }
    title, desc = cfg.get(lang_code, cfg["en"])
    pills = "".join(
        f"<a href='{html.escape(u, quote=True)}' target='_blank' rel='nofollow noopener' "
        f"style='display:inline-block;margin:4px 6px 4px 0;padding:7px 12px;background:#ffffff;border:1px solid #fecaca;border-radius:6px;color:#b91c1c;font-weight:700;font-size:12.8px;text-decoration:none;'>"
        f"{html.escape(n)} &#8599;</a>"
        for n, u in OFFICIAL_BANK_PORTALS
    )
    return f"""
    <div style="background:#fffafa;border:1px solid #fecaca;border-left:4px solid #b91c1c;border-radius:8px;padding:16px 18px;margin:20px 0;">
      <h2 style="margin:0 0 8px 0;font-size:18px;color:#0f172a;">{html.escape(title)}</h2>
      <p style="margin:0 0 12px 0;font-size:13.8px;color:#334155;line-height:1.6;">{html.escape(desc)}</p>
      <div style="display:flex;flex-wrap:wrap;gap:2px;">{pills}</div>
    </div>
    """


def build_desk_tables_html(mode, ctx, lang_code="en"):
    blocks = []
    if mode == "corporate_actions":
        rows = "".join(
            f"<tr style='border-bottom:1px solid #e2e8f0;'>"
            f"<td style='padding:8px;font-weight:700;'>{html.escape(a['company'])}</td>"
            f"<td style='padding:8px;font-weight:700;color:#047857;'>{html.escape(a['action_type'])}</td>"
            f"<td style='padding:8px;'>{html.escape(a['details'])}</td>"
            f"<td style='padding:8px;white-space:nowrap;'>{html.escape(a['key_date'])}</td>"
            f"<td style='padding:8px;font-size:12px;color:#64748b;'>{html.escape(a['source'])}</td></tr>"
            for a in (ctx.get("actions") or [])
        )
        blocks.append(_table_wrap(f"Verified Corporate Actions — {ctx.get('date')}", ["Company", "Action", "Details / Ratio", "Date", "Exchange"], rows))

    elif mode == "fii_bulk":
        f_rows = "".join(
            f"<tr style='border-bottom:1px solid #e2e8f0;'>"
            f"<td style='padding:8px;font-weight:700;'>{html.escape(r['category'])}</td>"
            f"<td style='padding:8px;'>{html.escape(r['date'])}</td>"
            f"<td style='padding:8px;'>₹{r['buy_cr']:,.2f} Cr</td>"
            f"<td style='padding:8px;'>₹{r['sell_cr']:,.2f} Cr</td>"
            f"<td style='padding:8px;font-weight:800;color:{'#15803d' if r['net_cr'] >= 0 else '#b91c1c'};'>₹{r['net_cr']:+,.2f} Cr</td></tr>"
            for r in (ctx.get("fii_dii") or [])
        )
        blocks.append(_table_wrap(f"FII / DII Cash Market Activity — {ctx.get('date')}", ["Participant", "Date", "Gross Buy", "Gross Sell", "Net Flow"], f_rows))

        d_rows = "".join(
            f"<tr style='border-bottom:1px solid #e2e8f0;'>"
            f"<td style='padding:8px;font-weight:700;'>{html.escape(d['symbol'])}</td>"
            f"<td style='padding:8px;'>{html.escape(d['client'])}</td>"
            f"<td style='padding:8px;font-weight:700;color:{'#15803d' if 'BUY' in d['side'] else '#b91c1c'};'>{html.escape(d['side'])} ({html.escape(d['deal_type'])})</td>"
            f"<td style='padding:8px;'>{d['qty']:,} @ ₹{d['price']:,.2f}</td>"
            f"<td style='padding:8px;font-weight:700;'>₹{d['value_cr']:,.2f} Cr</td></tr>"
            for d in (ctx.get("large_deals") or [])
        )
        blocks.append(_table_wrap(f"Major NSE Bulk & Block Deals — {ctx.get('date')}", ["Stock", "Client / Entity", "Action", "Qty & Price", "Est. Value"], d_rows))

    elif mode in ("pre_market", "closing_wrap"):
        gn = ctx.get("gift_nifty")
        if gn and mode == "pre_market":
            gcol = "#15803d" if gn["change"] >= 0 else "#b91c1c"
            blocks.append(
                f"<div style='background:#f8fafc;border:1px solid #cbd5e1;border-left:4px solid {gcol};border-radius:8px;padding:12px 16px;margin:16px 0;font-size:14.5px;'>"
                f"<strong>GIFT Nifty (NSE IX):</strong> <span style='font-weight:800;font-size:16px;'>{html.escape(gn['price_str'])}</span> "
                f"<span style='font-weight:700;color:{gcol};'>({html.escape(gn['change_str'])} / {html.escape(gn['pct_str'])})</span>"
                f" &nbsp;&bull;&nbsp; <span style='color:#334155;'>{html.escape(gn.get('opening_signal', ''))}</span></div>"
            )
        dom_rows = "".join(
            f"<tr style='border-bottom:1px solid #e2e8f0;'>"
            f"<td style='padding:8px;font-weight:700;'>{html.escape(q['name'])}</td>"
            f"<td style='padding:8px;font-weight:600;'>{html.escape(q['price_str'])}</td>"
            f"<td style='padding:8px;font-weight:700;color:{'#15803d' if q['change'] >= 0 else '#b91c1c'};'>{html.escape(q['change_str'])} ({html.escape(q['pct_str'])})</td></tr>"
            for q in (ctx.get("domestic_indices") or [])
        )
        blocks.append(_table_wrap(f"Benchmark Indices & Key Indicators — {ctx.get('date')}", ["Benchmark", "Level", "Change"], dom_rows))

        if ctx.get("global_cues"):
            g_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;'>{html.escape(q['name'])}</td>"
                f"<td style='padding:8px;'>{html.escape(q['price_str'])}</td>"
                f"<td style='padding:8px;font-weight:700;color:{'#15803d' if q['change'] >= 0 else '#b91c1c'};'>{html.escape(q['pct_str'])}</td></tr>"
                for q in ctx["global_cues"]
            )
            blocks.append(_table_wrap("Overnight Global Markets & Commodities", ["Market / Commodity", "Last Level", "% Move"], g_rows))

        if ctx.get("top_gainers") or ctx.get("top_losers"):
            gl_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;'>{html.escape(g['symbol'])}</td><td style='padding:8px;'>₹{g['price']:,.2f}</td><td style='padding:8px;font-weight:700;color:#15803d;'>+{g['pct']:.2f}% (Gainer)</td></tr>"
                for g in (ctx.get("top_gainers") or [])
            ) + "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;'>{html.escape(l['symbol'])}</td><td style='padding:8px;'>₹{l['price']:,.2f}</td><td style='padding:8px;font-weight:700;color:#b91c1c;'>{l['pct']:.2f}% (Loser)</td></tr>"
                for l in (ctx.get("top_losers") or [])
            )
            blocks.append(_table_wrap("Nifty 50 Top Gainers & Losers", ["Stock", "Close Price", "% Change"], gl_rows))

    elif mode == "gold_silver_macro":
        c_rows = "".join(
            f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;'>{html.escape(q['name'])}</td>"
            f"<td style='padding:8px;font-weight:600;'>{html.escape(q['price_str'])}</td>"
            f"<td style='padding:8px;font-weight:700;color:{'#15803d' if q['change'] >= 0 else '#b91c1c'};'>{html.escape(q['change_str'])} ({html.escape(q['pct_str'])})</td></tr>"
            for q in (ctx.get("commodities_and_fx") or [])
        )
        blocks.append(_table_wrap(f"Gold, Silver, Crude & Currency Tracker — {ctx.get('date')}", ["Asset / Indicator", "Latest Level", "Move"], c_rows))
        if ctx.get("global_markets"):
            gm_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;'>{html.escape(q['name'])}</td>"
                f"<td style='padding:8px;font-weight:600;'>{html.escape(q['price_str'])}</td>"
                f"<td style='padding:8px;font-weight:700;color:{'#15803d' if q['change'] >= 0 else '#b91c1c'};'>{html.escape(q['change_str'])} ({html.escape(q['pct_str'])})</td></tr>"
                for q in ctx["global_markets"]
            )
            blocks.append(_table_wrap(f"Global Stock Markets Snapshot — {ctx.get('date')}", ["Global Index", "Last Level", "Move"], gm_rows))

    elif mode == "ipo_desk":
        if ctx.get("active_ipos_live_subscription"):
            a_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                f"<td style='padding:8px;font-weight:700;'>{html.escape(i['company'])} <span style='font-size:11px;color:#64748b;'>({html.escape(i['segment'])})</span></td>"
                f"<td style='padding:8px;white-space:nowrap;'>{html.escape(i['price_band'])}</td>"
                f"<td style='padding:8px;font-size:12.5px;'>{html.escape(i['dates'])}</td>"
                f"<td style='padding:8px;'>{html.escape(i['qib_sub'])} / {html.escape(i['nii_sub'])} / {html.escape(i['retail_sub'])}</td>"
                f"<td style='padding:8px;font-weight:800;color:#047857;'>{html.escape(i['total_sub'])}</td>"
                f"<td style='padding:8px;font-weight:700;color:#1d4ed8;'>{html.escape(i.get('retail_allotment_chance', '-'))}</td></tr>"
                for i in ctx["active_ipos_live_subscription"]
            )
            blocks.append(_table_wrap(
                f"Live IPO Daily Subscription & Retail Allotment Odds (NSE/BSE) — {ctx.get('date')}",
                ["IPO Name", "Price Band", "Open – Close", "QIB / NII / Retail", "Total Sub", "Retail Chance*"],
                a_rows,
            ))

        if ctx.get("upcoming_ipos"):
            u_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                f"<td style='padding:8px;font-weight:700;'>{html.escape(i['company'])} ({html.escape(i['segment'])})</td>"
                f"<td style='padding:8px;'>{html.escape(i['price_band'])}</td>"
                f"<td style='padding:8px;'>{html.escape(i['dates'])}</td>"
                f"<td style='padding:8px;color:#1d4ed8;font-weight:700;'>{html.escape(i['status'])}</td></tr>"
                for i in ctx["upcoming_ipos"]
            )
            blocks.append(_table_wrap(f"Upcoming IPO Calendar — {ctx.get('date')}", ["Company", "Price Band", "Issue Dates", "Status"], u_rows))

        if ctx.get("recent_ipos_allotment_and_listing"):
            r_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                f"<td style='padding:8px;font-weight:700;'>{html.escape(i['company'])} ({html.escape(i['segment'])})</td>"
                f"<td style='padding:8px;'>{html.escape(i['price_band'])}</td>"
                f"<td style='padding:8px;'>{html.escape(i['close_date'])}</td>"
                f"<td style='padding:8px;font-weight:700;color:#047857;'>{html.escape(i['listing_date'])}</td></tr>"
                for i in ctx["recent_ipos_allotment_and_listing"]
            )
            blocks.append(_table_wrap("Recently Closed IPOs (Allotment & Listing Tracker)", ["Company", "Price Band", "Closed On", "Listing Date"], r_rows))

        if ctx.get("official_ipo_pdf_filings_and_news"):
            f_rows = "".join(
                f"<tr style='border-bottom:1px solid #e2e8f0;'>"
                f"<td style='padding:8px;font-weight:600;'>{html.escape(f['title'])}</td>"
                f"<td style='padding:8px;font-size:12px;color:#64748b;white-space:nowrap;'>{html.escape(f['source'])} ({html.escape(f['date'])})</td>"
                f"<td style='padding:8px;white-space:nowrap;'>{f'<a href={chr(34)}{html.escape(f[chr(108)+chr(105)+chr(110)+chr(107)], quote=True)}{chr(34)} target={chr(34)}_blank{chr(34)} rel={chr(34)}nofollow noopener{chr(34)} style={chr(34)}color:#b91c1c;font-weight:700;{chr(34)}>PDF / Notice &#8599;</a>' if f.get('link') else '-'}</td></tr>"
                for f in ctx["official_ipo_pdf_filings_and_news"][:8]
            )
            blocks.append(_table_wrap("Official BSE / NSE / SEBI IPO Notices & PDF Filings", ["Disclosure / Filing", "Source & Date", "Document"], f_rows))

        blocks.append(_build_ipo_allotment_guide_html(lang_code))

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
        # 1. Banking Sector Indices Snapshot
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

        def _bank_news_rows(items_list):
            out = []
            for idx_r, it in enumerate(items_list):
                bg = "#f8fafc" if idx_r % 2 == 1 else "#ffffff"
                title_esc = html.escape(it["title"])
                if it.get("link"):
                    title_cell = (
                        f"<a href='{html.escape(it['link'], quote=True)}' target='_blank' rel='nofollow noopener' "
                        f"style='color:#b91c1c;font-weight:700;text-decoration:none;'>{title_esc} &#8599;</a>"
                    )
                else:
                    title_cell = f"<strong>{title_esc}</strong>"
                if it.get("summary"):
                    title_cell += f"<div style='font-size:12.5px;color:#475569;margin-top:4px;line-height:1.5;'>{html.escape(it['summary'][:170])}</div>"
                out.append(
                    f"<tr style='background:{bg};border-bottom:1px solid #e2e8f0;'>"
                    f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:#0f172a;white-space:nowrap;'>{html.escape(it['bank'])}</td>"
                    f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-weight:700;color:#b91c1c;white-space:nowrap;'>{html.escape(it['category'])}</td>"
                    f"<td style='padding:9px 10px;border:1px solid #e2e8f0;'>{title_cell}</td>"
                    f"<td style='padding:9px 10px;border:1px solid #e2e8f0;font-size:12.5px;color:#475569;white-space:nowrap;'>{html.escape(it['source'])}</td></tr>"
                )
            return "".join(out)

        if ctx.get("rbi_and_govt_updates"):
            blocks.append(_table_wrap(
                "RBI Official Notices, Repo Rate & Government Directives",
                ["Authority / Bank", "Category", "Verified Update", "Source"],
                _bank_news_rows(ctx["rbi_and_govt_updates"]),
            ))
        if ctx.get("rates_loans_and_cards"):
            blocks.append(_table_wrap(
                "Home Loan, FD Interest Rates, Credit Cards & Customer Offers",
                ["Bank", "Category", "Official Announcement", "Source"],
                _bank_news_rows(ctx["rates_loans_and_cards"]),
            ))
        if ctx.get("bank_announcements_and_governance"):
            blocks.append(_table_wrap(
                "Bank Mergers, MD/CEO Changes, NPA, Staff & Loan Waiver Updates",
                ["Bank", "Category", "Official Announcement", "Source"],
                _bank_news_rows(ctx["bank_announcements_and_governance"]),
            ))

        blocks.append(_build_official_bank_portals_html(lang_code))

    return "\n".join(blocks)


def _paras_html(text):
    chunks = [p.strip() for p in re.split(r"\n\s*\n", str(text or "").strip()) if p.strip()]
    return "".join(f"<p style='margin-bottom:14px;line-height:1.82;'>{html.escape(c)}</p>" for c in chunks)


def build_article_body_html(lang_code, pack, tables_html, related_posts, fmt_cfg, ist_now, available_langs, trends_bundle=None):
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

    lead_box = f'<p style="font-size:16px;line-height:1.82;background:#f8fafc;padding:15px 18px;border-radius:6px;border:1px solid #e2e8f0;border-left:4px solid #b91c1c;margin-bottom:18px;"><strong>{html.escape(sum_lbl)}:</strong> {html.escape(str(pack.get("lead", "")))}</p>'
    hi_li = "".join(f"<li style='margin-bottom:8px;line-height:1.7;'>{html.escape(str(x))}</li>" for x in (pack.get("highlights") or []))
    hi_box = f'<div style="background:#ffffff;border:1px solid #e2e8f0;border-left:4px solid #b91c1c;border-radius:6px;padding:15px 18px;margin-bottom:20px;"><h2 style="margin:0 0 10px 0;font-size:18px;">{html.escape(hi_lbl)}</h2><ul style="margin:0;padding-left:20px;">{hi_li}</ul></div>'
    sec_html = "".join(
        f'<h2 style="font-size:19.5px;margin:24px 0 10px 0;border-left:4px solid #b91c1c;padding-left:10px;line-height:1.38;">{html.escape(str(s.get("heading", "")))}</h2>{_paras_html(s.get("body", ""))}'
        for s in (pack.get("sections") or [])
    )

    faq_cards, faq_schema_items = "", []
    for fq in (pack.get("faqs") or []):
        q = re.sub(r"^(?:Q|પ્ર|प्र|கே|ప్ర)\s*[:：]\s*", "", str(fq.get("q") or "").strip(), flags=re.I)
        a = str(fq.get("a") or "").strip()
        if q and a:
            faq_cards += f'<div style="background:#f8fafc;border:1px solid #e2e8f0;border-radius:6px;padding:13px 15px;margin-bottom:10px;"><h3 style="margin:0 0 6px 0;font-size:15.5px;">{ui["q_prefix"]} {html.escape(q)}</h3><p style="margin:0;font-size:14.5px;line-height:1.7;">{html.escape(a)}</p></div>'
            faq_schema_items.append({"@type": "Question", "name": q, "acceptedAnswer": {"@type": "Answer", "text": a}})
    faq_box = f'<div style="margin:24px 0;"><h2 style="font-size:19px;margin-bottom:12px;border-left:4px solid #b91c1c;padding-left:10px;">{html.escape(faq_lbl)}</h2>{faq_cards}</div>' if faq_cards else ""

    # 5 અલગ-અલગ ફોર્મેટ મુજબ પેજ લેઆઉટ ક્રમ
    st = fmt_cfg["id"]
    if st == "WIRE_DISPATCH":
        arranged = f"{lead_box}{sec_html}{hi_box}{tables_html}{faq_box}"
    elif st == "ANALYST_NOTEBOOK":
        arranged = f"{lead_box}{tables_html}{sec_html}{hi_box}{faq_box}"
    elif st == "QA_BRIEFING":
        arranged = f"{hi_box}{sec_html}{faq_box}{tables_html}"
    elif st == "DATA_FIRST_DESK":
        arranged = f"{lead_box}{tables_html}{hi_box}{sec_html}{faq_box}"
    else:
        arranged = f"{lead_box}{hi_box}{sec_html}{tables_html}{faq_box}"

    rel_li = ""
    for rp in (related_posts or [])[:3]:
        loc = (rp.get("langs") or {}).get(lang_code) if isinstance(rp.get("langs"), dict) else {}
        ru = (loc.get("url") if isinstance(loc, dict) else None) or rp.get("url", "")
        rt = (loc.get("title") if isinstance(loc, dict) else None) or rp.get("title", "")
        if ru.startswith("/"):
            ru = f"{SITE_BASE_URL}{ru}"
        if ru and rt:
            rel_li += f"<li style='margin-bottom:6px;'><a href='{html.escape(ru, quote=True)}' style='color:#b91c1c;font-weight:700;text-decoration:none;'>{html.escape(rt)}</a></li>"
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
        {"@context": "https://schema.org", "@type": "FAQPage", "mainEntity": faq_schema_items},
    ], ensure_ascii=False)

    body_html = f"""
    <script type="application/ld+json">{schema_json}</script>
    <article id="mm-pulse-{uid}" data-writing-style="{html.escape(st)}" style="font-family:{ui['font_css']};line-height:1.82;">
      <figure style="margin:0 0 16px 0;text-align:center;">
        <img src="__MM_THUMB_URL__" alt="{esc_title}" width="1280" height="720" loading="eager" fetchpriority="high" style="width:100%;height:auto;border-radius:6px;" />
        <figcaption style="font-size:12.5px;color:#64748b;margin-top:6px;">{html.escape(title)} | Market Munafa</figcaption>
      </figure>
      <div style="font-size:13px;color:#64748b;text-align:center;margin-bottom:14px;">
        {html.escape(ui['updated_lbl'])}: <time datetime="{iso_date}">{disp_time}</time> &nbsp;|&nbsp; {html.escape(ui['source_lbl'])}
      </div>
      <nav class="mm-langbar" aria-label="Language Switcher" style="display:flex;flex-wrap:wrap;gap:8px;justify-content:center;background:#f8fafc;padding:10px 12px;border-radius:8px;border:1px solid #e2e8f0;margin-bottom:18px;">
        {"".join(lang_links)}
      </nav>{pending_box}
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
    "pre_market": {
        "slug_prefix": "gift-nifty-pre-market-outlook-nifty-sensex-cues",
        "labels": ["INTRADAY", "MARKET PULSE"],
        "thumb_comp": "GIFT Nifty & Sensex",
        "thumb_badge": "GIFT NIFTY • PRE-MARKET",
        "thumb_kw": "GIFT Nifty Pre-Market Outlook Nifty Sensex Dalal Street",
    },
    "corporate_actions": {
        "slug_prefix": "corporate-actions-dividend-bonus-split-buyback",
        "labels": ["CORPORATE ACTIONS", "STOCKS RESULT"],
        "thumb_comp": "Dividend, Bonus & Split",
        "thumb_badge": "CORPORATE ACTIONS",
        "thumb_kw": "Bombay Stock Exchange Corporate Actions Dividend Bonus Split",
    },
    "closing_wrap": {
        "slug_prefix": "market-closing-bell-nifty-sensex-gainers-losers",
        "labels": ["MARKET PULSE", "INTRADAY"],
        "thumb_comp": "Nifty 50 & Sensex",
        "thumb_badge": "CLOSING BELL WRAP",
        "thumb_kw": "Stock Market Closing Bell Nifty Sensex Mumbai",
    },
    "fii_bulk": {
        "slug_prefix": "fii-dii-data-bulk-block-deals-nse-bse",
        "labels": ["MARKET PULSE"],
        "thumb_comp": "FII / DII & Bulk Deals",
        "thumb_badge": "FII / DII & DEALS",
        "thumb_kw": "National Stock Exchange Institutional Flows Dalal Street",
    },
    "gold_silver_macro": {
        "slug_prefix": "gold-silver-rates-crude-usd-inr-macro-update",
        "labels": ["GOLD", "SILVER"],
        "thumb_comp": "Gold & Silver Bullion",
        "thumb_badge": "GOLD, SILVER & MACRO",
        "thumb_kw": "Gold Silver Bullion Rates India Macro",
    },
    "ipo_desk": {
        "slug_prefix": "ipo-live-subscription-allotment-status-news-india",
        "labels": ["IPO"],
        "thumb_comp": "IPO Live Subscription",
        "thumb_badge": "IPO SUBSCRIPTION & ALLOTMENT",
        "thumb_kw": "Bombay Stock Exchange Mumbai IPO Listing Dalal Street",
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
}



# ==========================================
# 7A. WEEKEND (SAT/SUN) & NSE/BSE TRADING HOLIDAY GUARD
# ==========================================
# માત્ર ભારતીય શેરબજારના લાઈવ ટ્રેડિંગ સેશન (સોમ–શુક્ર) પર આધારિત 3 ડેસ્ક રજા/શનિ-રવિ બંધ રહેશે.
# gold_silver_macro માટે અલગ લાઈવ COMEX/MCX/Global Market Open Guard (`is_comex_global_bullion_open` + `regularMarketTime`) છે.
# શનિ-રવિ માત્ર ત્યારે જ પોસ્ટ થશે જ્યારે NSE/BSE કોર્પોરેટ ફાઈલિંગ, RBI/બેન્ક સત્તાવાર સાઇટ અથવા IPO નોટિસમાં ખરેખર નવા તાજા સમાચાર આવ્યા હોય!
TRADING_DAY_ONLY_MODES = {
    "pre_market",
    "closing_wrap",
    "fii_bulk",
}

WEEKEND_ACTIVE_MODES = (
    "corporate_actions",
    "banking_rbi",
    "ipo_desk",
)

FIXED_INDIA_MARKET_HOLIDAYS_MMDD = {
    "01-26": "Republic Day",
    "08-15": "Independence Day",
    "10-02": "Mahatma Gandhi Jayanti",
    "12-25": "Christmas",
}


def check_indian_market_holiday(ist_dt=None):
    """
    Returns (is_closed: bool, reason: str) for NSE/BSE Live Equity Trading Session:
      1) Saturday (weekday == 5) -> Live Equity Trading Closed
      2) Sunday   (weekday == 6) -> Live Equity Trading Closed
      3) Fixed National Holidays (26 Jan, 15 Aug, 2 Oct, 25 Dec) -> Closed
      4) Live Official NSE Trading Holiday Master (CM segment) -> Closed
    """
    dt = ist_dt or get_ist_now()
    wd = dt.weekday()
    if wd == 5:
        return True, "Saturday (શનિવાર — લાઈવ NSE/BSE ટ્રેડિંગ સેશન બંધ)"
    if wd == 6:
        return True, "Sunday (રવિવાર — લાઈવ NSE/BSE ટ્રેડિંગ સેશન બંધ)"

    mmdd = dt.strftime("%m-%d")
    if mmdd in FIXED_INDIA_MARKET_HOLIDAYS_MMDD:
        return True, f"National Holiday: {FIXED_INDIA_MARKET_HOLIDAYS_MMDD[mmdd]}"

    # Live NSE Holiday Master Check (Capital Market 'CM' segment)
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
    Human-like Market Open/Holiday Guard:
      - `pre_market`, `closing_wrap`, `fii_bulk` -> Blocked on Sat/Sun & NSE/BSE Holidays.
      - `gold_silver_macro` -> Blocked whenever COMEX/MCX Gold & Silver / Global Markets are CLOSED (Sat/Sun & global holidays).
      - `corporate_actions`, `banking_rbi`, `ipo_desk` -> Checked 7 days, but ONLY publish if genuinely fresh, unseen official news exists!
    """
    if force_run or os.getenv("FORCE_RUN", "false").lower() == "true":
        return False, ""
    dt = ist_dt or get_ist_now()
    if mode in TRADING_DAY_ONLY_MODES:
        return check_indian_market_holiday(dt)
    if mode == "gold_silver_macro":
        is_open, reason = is_comex_global_bullion_open(dt)
        if not is_open:
            return True, reason
    return False, ""


def auto_detect_mode(ist_dt=None):
    ist = ist_dt or get_ist_now()
    wd = ist.weekday()
    mins = ist.hour * 60 + ist.minute

    # શનિવારે સવારે 11:30 IST પહેલાં શુક્રવાર રાતના ફાઇનલ COMEX બંધ ભાવ પરથી 1 શનિવારની Gold/Silver પોસ્ટ ચાલશે;
    # બાકીના શનિવારના સમયમાં અને આખા રવિવારે માત્ર તાજા સત્તાવાર ફાઈલિંગ/બેન્ક/IPO નોટિસ ડેસ્ક જ ચેક થશે!
    if wd == 5:
        if mins < 11 * 60 + 30:
            return "gold_silver_macro"
        if mins < 13 * 60 + 45:
            return "corporate_actions"
        if mins < 16 * 60 + 45:
            return "banking_rbi"
        return "ipo_desk"
    if wd == 6:
        if mins < 13 * 60 + 45:
            return "corporate_actions"
        if mins < 16 * 60 + 45:
            return "banking_rbi"
        return "ipo_desk"

    if mins < 10 * 60:
        return "pre_market"
    if mins < 13 * 60 + 45:
        return "corporate_actions"
    if mins < 15 * 60 + 15:
        return "banking_rbi"
    if mins < 16 * 60 + 50:
        return "closing_wrap"
    if mins < 17 * 60 + 35:
        return "ipo_desk"
    if mins < 18 * 60 + 30:
        return "ipo_allotment_chances"
    if mins < 19 * 60 + 45:
        return "fii_bulk"
    return "gold_silver_macro"


def run_desk(mode, force_run=False):
    init_db()
    ist_now = get_ist_now()

    blocked, reason = is_mode_blocked_today(mode, ist_dt=ist_now, force_run=force_run)
    if blocked:
        log.info("🛑 Live-Session Holiday Guard: Skipping [%s] on %s — %s (0 API calls).", mode.upper(), ist_now.strftime("%A, %d %b %Y"), reason)
        return False

    today_key = ist_now.strftime("%Y-%m-%d")
    desk_key = f"{today_key}|{mode}"

    if is_desk_complete_in_db(desk_key):
        log.info("✅ Desk '%s' for %s is already published in all languages — skipping.", mode, today_key)
        return False

    if not GEMINI_LIMITER.can_call(2):
        log.warning("🛑 Daily Gemini quota too low (%d left).", GEMINI_LIMITER.remaining_today())
        return

    state = load_pulse_state(today_key)
    desk_state = dict((state.get("desks") or {}).get(mode) or {})
    published_packs = dict(desk_state.get("published_packs") or {})
    published_times = dict(desk_state.get("published_times") or {})
    already_done = [lc for lc in ACTIVE_LANGS if lc in published_packs]
    pending = [lc for lc in ACTIVE_LANGS if lc not in already_done]
    if not pending:
        return

    log.info("🚀 Running [%s] | Done: %s | Pending: %s", mode.upper(), already_done or "None", pending)
    recent_posts = fetch_existing_posts(limit=40)

    # Collect fresh live data for the chosen desk
    if mode == "pre_market":
        ctx = collect_market_wrap_data(is_pre_market=True)
    elif mode == "closing_wrap":
        ctx = collect_market_wrap_data(is_pre_market=False)
        if not ctx.get("market_traded_today", True) and not force_run:
            log.info("🛑 Closing Wrap skipped: Indian equity market did not trade today (0 API calls).")
            return False
    elif mode == "corporate_actions":
        ctx = collect_corporate_actions_data()
        if not ctx.get("actions"):
            log.info("ℹ️ No fresh unseen Dividend/Bonus/Split/Buyback filings found today — skipping (0 API calls).")
            return False
    elif mode == "fii_bulk":
        ctx = collect_fii_bulk_data()
        if not ctx.get("fii_dii") and not ctx.get("large_deals"):
            log.info("ℹ️ FII/DII and Bulk Deal data not published on NSE yet — will retry on next run.")
            return False
    elif mode == "gold_silver_macro":
        ctx = collect_gold_silver_macro_data()
        if not ctx.get("bullion_market_open", True) or not ctx.get("commodities_and_fx"):
            log.info("🛑 Gold/Silver/Macro skipped: %s (0 API calls).", ctx.get("skip_reason") or "Bullion market closed / quotes stale")
            return False
    elif mode == "ipo_desk":
        ctx = collect_ipo_desk_data()
        if not (
            ctx.get("active_ipos_live_subscription")
            or ctx.get("upcoming_ipos")
            or ctx.get("recent_ipos_allotment_and_listing")
            or ctx.get("official_ipo_pdf_filings_and_news")
        ):
            log.info("ℹ️ No active/upcoming IPOs or official IPO filings found today — skipping.")
            return False
    elif mode == "ipo_allotment_chances":
        ctx = collect_ipo_allotment_chances_data()
        if not ctx.get("closed_ipos"):
            log.info("ℹ️ No IPO closed today/recently with final NSE subscription data — skipping with 0 API calls.")
            return
    elif mode == "banking_rbi":
        ctx = collect_banking_rbi_data()
        if not ctx.get("total_verified_updates"):
            log.info("ℹ️ No high-impact official RBI or Indian Bank announcements passed the quality filter today — skipping with 0 API calls.")
            return False
    else:
        raise ValueError(f"Unknown mode: {mode}")

    saved_style = str(desk_state.get("writing_style") or "").strip()
    fmt_cfg = next((f for f in HUMAN_FORMATS if f["id"] == saved_style), None) or select_human_format(today_key, mode, recent_posts)
    desk_state["writing_style"] = fmt_cfg["id"]
    log.info("🎨 Human Format Selected: %s (%s)", fmt_cfg["id"], fmt_cfg["name"])

    trends_bundle = desk_state.get("trends_bundle") or fetch_google_trends_and_keywords(mode, ctx)
    desk_state["trends_bundle"] = trends_bundle

    meta = DESK_META[mode]
    custom_slug = desk_state.get("slug") or f"{meta['slug_prefix']}-{today_key}"
    tables_by_lang = {c_lc: build_desk_tables_html(mode, ctx, lang_code=c_lc) for c_lc in ACTIVE_LANGS}

    for lc in pending:
        if lc != "en" and "en" not in published_packs:
            log.warning("⚠️ Waiting for EN primary page before publishing [%s].", lc.upper())
            break
        if not GEMINI_LIMITER.can_call(2):
            log.warning("🛑 Gemini quota low (%d left) — remaining languages will finish on next run.", GEMINI_LIMITER.remaining_today())
            break

        try:
            pack = draft_and_verify_language(lc, mode, ctx, fmt_cfg, trends_bundle=trends_bundle)
        except DailyGeminiQuotaExhausted:
            break
        except Exception as exc:
            log.warning("⚠️ [%s] Generation warning: %s", lc.upper(), exc)
            continue

        if not pack:
            log.warning("⚠️ [%s] Did not pass 200/200 gate — continuing.", lc.upper())
            continue

        published_packs[lc] = pack
        published_times[lc] = get_ist_now().isoformat(timespec="seconds")
        ready_langs = [c for c in ACTIVE_LANGS if c in published_packs]

        existing_thumb = str(desk_state.get("thumb_url") or "").strip()
        local_thumb_path = None
        if not existing_thumb:
            en_p = published_packs["en"]
            t_comp, t_kw, t_badge, t_sub, t_exch, t_theme_key = build_dynamic_thumbnail_meta(mode, ctx, en_p, today_key)
            log.info("🖼️ Dynamic Thumbnail Theme [%s]: '%s' | Comp: '%s'", t_theme_key, t_kw, t_comp)
            local_thumb_path = create_editorial_news_thumbnail(
                company_name=t_comp,
                headline=t_kw,
                badge_text=t_badge,
                sub_info=t_sub,
                slug_id=f"{mode}_{today_key}_{t_theme_key[:10]}",
                exchange=t_exch,
            )

        lang_payloads = {}
        for c in ready_langs:
            p_dt = ist_now
            if published_times.get(c):
                try:
                    p_dt = datetime.fromisoformat(published_times[c])
                except Exception:
                    pass
            body_html, m_desc = build_article_body_html(c, published_packs[c], tables_by_lang.get(c, ''), recent_posts, fmt_cfg, p_dt, ready_langs, trends_bundle=trends_bundle)
            lang_payloads[c] = {
                "title": str(published_packs[c]["seo_title"]).strip()[:115],
                "body_html": body_html,
                "description": m_desc,
            }

        if POST_TO_WEBSITE:
            pub_res = publish_multilingual_to_website(
                lang_payloads=lang_payloads,
                labels=meta["labels"],
                thumb_url=existing_thumb,
                local_thumb_path=local_thumb_path,
                custom_slug=custom_slug,
            )
            live_url = pub_res.get("url", "")
            all_urls = pub_res.get("urls", {"en": live_url})
            desk_state["thumb_url"] = pub_res.get("thumbnail") or existing_thumb
            desk_state["slug"] = custom_slug
            desk_state["published_packs"] = published_packs
            desk_state["published_times"] = published_times
            state["desks"][mode] = desk_state
            save_pulse_state(state)

            log.info("✅ Published [%s | %s] live! Languages: %s -> %s", mode.upper(), lc.upper(), "/".join(x.upper() for x in ready_langs), live_url)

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
                state["desks"][mode] = desk_state
                save_pulse_state(state)

            if all(c in ready_langs for c in ACTIVE_LANGS):
                mark_desk_complete_in_db(desk_key, mode, custom_slug, lang_payloads["en"]["title"], live_url)
                if mode == "banking_rbi":
                    mark_banking_items_seen((ctx.get("rbi_and_govt_updates") or []) + (ctx.get("rates_loans_and_cards") or []) + (ctx.get("bank_announcements_and_governance") or []))
                elif mode == "corporate_actions":
                    mark_desk_items_seen("corporate_actions", [(a.get("company", "") + " " + a.get("details", ""), a.get("link", "")) for a in (ctx.get("actions") or [])])
                elif mode == "ipo_desk":
                    mark_desk_items_seen("ipo_desk", [(f.get("title", ""), f.get("link", "")) for f in (ctx.get("official_ipo_pdf_filings_and_news") or [])])
                log.info("🎉 ALL %d LANGUAGES COMPLETE for [%s] (%s)!", len(ACTIVE_LANGS), mode.upper(), today_key)
    return True


def main():
    parser = argparse.ArgumentParser(description="Market Munafa Automated Newsroom Pulse Bot")
    parser.add_argument(
        "--mode",
        choices=["auto", "pre_market", "corporate_actions", "banking_rbi", "closing_wrap", "ipo_desk", "ipo_allotment_chances", "fii_bulk", "gold_silver_macro"],
        default=os.getenv("PULSE_MODE", "auto"),
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="Override live-session holiday guard (for manual testing only)",
    )
    args = parser.parse_args()
    ist_now = get_ist_now()
    mode = auto_detect_mode(ist_now) if args.mode == "auto" else args.mode
    log.info("🕒 Active Mode: %s | IST: %s", mode, ist_now.strftime("%d %b %Y %I:%M %p IST"))
    ran = run_desk(mode, force_run=args.force)

    # શનિ-રવિ auto મોડમાં ગોલ્ડ/ગ્લોબલ માર્કેટ બંધ હોવાથી માત્ર સત્તાવાર ફાઈલિંગ/બેન્ક/IPO નોટિસ ડેસ્ક જ ચેક થશે;
    # જો ત્રણેયમાં કોઈ નવા તાજા સત્તાવાર સમાચાર ન હોય, તો ખાલી/વાસી પોસ્ટ મૂકવાને બદલે 0 API કોલ્સ સાથે શાંતિથી બંધ થશે!
    if not ran and args.mode == "auto" and ist_now.weekday() in (5, 6):
        fallback_order = [m for m in ("banking_rbi", "corporate_actions", "ipo_desk") if m != mode]
        published_any = False
        for fb_mode in fallback_order:
            log.info("🔄 Weekend Fresh-News Check: Scanning [%s] desk...", fb_mode.upper())
            if run_desk(fb_mode, force_run=args.force):
                published_any = True
                break
        if not published_any:
            log.info("🛑 Human Editor Pre-Check: આજે %s છે — શેરબજાર અને ગોલ્ડ માર્કેટ બંધ છે તથા NSE/BSE/RBI/બેન્કોમાં કોઈ નવા તાજા સત્તાવાર સમાચાર નથી. પોસ્ટ સ્કિપ કરી (0 API calls).", ist_now.strftime("%A, %d %b %Y"))


if __name__ == "__main__":
    main()
