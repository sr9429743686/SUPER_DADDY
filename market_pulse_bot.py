"""
market_pulse_bot.py — Market Munafa Editorial Publishing Engine (Manual Only)
=============================================================================
Dedicated 2-Desk Human-Quality Editorial System for marketmunafa.com:
  1. `upcoming_ipo_review` — Manual IPO Reviews strictly from user-uploaded PDFs
                             or user-provided links in `ipo_queue.json` / `ipo_pdfs/` ONLY.
                             (ZERO auto-discovery, ZERO external IPO portals, ZERO paid search.)
  2. `banking_rbi`         — Official RBI & Indian Bank Announcements strictly from
                             rbi.org.in, pib.gov.in, official bank websites & exchange filings
                             published on TODAY'S IST DATE ONLY (ZERO stale/old news).

Removed completely per editorial policy:
  - GIFT Nifty, Pre-Market, Closing Bell, Corporate Actions, FII/DII, Gold, Silver,
    Crude Oil, Forex/USD-INR, Global Markets, Auto IPO Subscription & Allotment desks.
"""

import argparse
import difflib
import hashlib
import html
import io
import json
import logging
import os
import re
import sqlite3
import time
import urllib.parse
import warnings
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
# 1. CONFIGURATION & OFFICIAL FEEDS (BANKING/RBI & MANUAL IPO ONLY)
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

# Paid Google Search is strictly disabled — 100% direct official sources & user-uploaded PDFs/links only
ENABLE_PAID_GOOGLE_SEARCH = False
IPO_QUEUE_FILE = os.getenv("IPO_QUEUE_FILE", "ipo_queue.json").strip() or "ipo_queue.json"
IPO_PDF_DIR = os.getenv("IPO_PDF_DIR", "ipo_pdfs").strip() or "ipo_pdfs"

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
MAX_UPCOMING_IPO_POSTS_PER_RUN = 0
MAX_UPCOMING_IPO_POSTS_PER_DAY = 0
SEND_TO_TELEGRAM = os.getenv("SEND_TO_TELEGRAM", "true").lower() == "true"

REQUIRED_TOTAL_SCORE = 200
MAX_AUDIT_ROUNDS = max(2, min(4, int(os.getenv("MAX_AUDIT_ROUNDS", "2"))))
MIN_ENGLISH_WORDS = 380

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

# Strictly Official RBI, Govt of India & Exchange Bank Feeds ONLY
OFFICIAL_FEEDS = {
    "rbi_press": "https://rbi.org.in/pressreleases_rss.xml",
    "rbi_notifications": "https://rbi.org.in/notifications_rss.xml",
    "rbi_speeches": "https://rbi.org.in/speeches_rss.xml",
    "pib_finance": "https://pib.gov.in/RssMain.aspx?ModId=6&Lang=1&Regid=3",
    "nse_announcements": "https://nsearchives.nseindia.com/content/RSS/Online_announcements.xml",
    "bse_announcements": "https://www.bseindia.com/data/xml/announcements.aspx",
    "bse_notices": "https://www.bseindia.com/data/xml/notices.xml",
}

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
    r"\b(bank|nse|bse|sebi|rbi|npci|ipo|ipos|drhp|udrhp|rhp|qib|nii|snii|bnii|rii|hni|retail|"
    r"allotment|subscription|listing|sme|mainboard|anchor|lot|ofs|pan|upi|asba|demat|kfintech|"
    r"mufg|intime|bigshare|skyline|cameo|pdf|ebitda|pat|roe|roce|yoy|qoq|cr|rs|ist|am|pm|fy\d{2}|h[12]|q[1-4]|"
    r"mpc|repo|crr|slr|sdf|msf|mclr|eblr|rllr|npa|gnpa|nnpa|pcr|emi|fd|rd|kyc|ots|bps|dfs|pib|rrb|psu|cbdc|atm|neft|rtgs|imps|rupay|visa|mastercard|"
    r"sbi|hdfc|icici|pnb|bob|idfc|first|axis|kotak|union|central|indian|canara|indusind|federal|bandhan|rbl|idbi|uco|iob|gramin|bggb|sgb|md|ceo|hr|da|card|cards|credit|debit|loan|loans|home|offer|offers|lounge|cashback|banks|banking|"
    r"mgt|cin|roc|mca|indas|jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec|limited|ltd|india|industries|corp)\b",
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
    "at the end of the day", "time will tell", "a closer look", "worth noting",
    "plays a crucial role", "plays a vital role", "a testament to", "stands as a",
    # Fake attributions & SEBI-unsafe claims
    "market observers note", "market observers say", "analysts say", "analysts note",
    "experts say", "experts believe", "sources say",
    "guaranteed profit", "guaranteed return", "sure shot", "jackpot call",
    "buy now", "strong buy", "sell now", "target price", "price target", "multibagger",
    # Zero self-disclosure of AI / bot / automated generation
    "artificial intelligence", "ai-generated", "ai generated", "automated bot",
    "automated report", "generated by ai", "chatgpt", "gemini ai", "machine generated",
    "automated system", "ai tool", "language model", "using ai", "by a bot",
    # Robotic / machine-translated Gujarati phrases
    "વધુમાં જણાવીએ તો", "ખાસ નોંધનીય છે કે", "એકંદરે જોઈએ તો", "અંતમાં કહીએ તો",
    "નોંધનીય બાબત એ છે કે", "પરિણામ સ્વરૂપે", "આ લેખમાં આપણે", "ચાલો જાણીએ",
    "ચાલો નજર કરીએ", "આ રિપોર્ટમાં આપણે", "એક મહત્વપૂર્ણ વળાંક",
    "બજારના નિરીક્ષકો", "નિષ્ણાતોનું માનવું છે", "બૌર્સીસ", "ગેરંટીડ નફો", "ટાર્ગેટ પ્રાઇસ",
    "બોટ દ્વારા", "એઆઈ દ્વારા", "ઓટોમેટેડ રિપોર્ટ", "ઓટોમેટેડ", "આર્ટિફિશિયલ ઇન્ટેલિજન્સ",
    # Robotic / machine-translated Hindi phrases
    "इसके अलावा,", "यह ध्यान देने योग्य है कि", "निष्कर्ष के तौर पर", "संक्षेप में कहें तो",
    "महत्वपूर्ण बात यह है कि", "इस लेख में हम", "आइए जानते हैं", "आइए नजर डालते हैं",
    "परिणामस्वरूप", "एक अहम मोड़", "कुल मिलाकर देखें तो", "अंत में,",
    "बाजार पर्यवेक्षकों", "विशेषज्ञों का मानना है", "टारगेट प्राइस", "शेयर भागेगा",
    "बॉट द्वारा", "एआई द्वारा", "ऑटोमेटेड रिपोर्ट", "ऑटोमेटेड", "आर्टिफिशियल इंटेलिजेंस",
    # AI finance fluff & brochure clichés
    "robust growth", "strong fundamentals", "solid track record", "well-positioned", "well positioned",
    "strategic expansion", "comprehensive overview", "plays a pivotal role", "significant traction",
    "noteworthy", "healthy margins", "strong market presence", "impressive growth", "stands out as",
    "worth watching closely", "investors should keep an eye",
    "મજબૂત ફંડામેન્ટલ્સ", "સારો ટ્રેક રેકોર્ડ", "મહત્વપૂર્ણ ભૂમિકા ભજવે છે", "વ્યાપક વિશ્લેષણ",
    "मजबूत फंडामेंटल", "शानदार ट्रैक रिकॉर्ड", "अहम भूमिका निभाती है", "विस्तृत विश्लेषण",
    "વિષય બની શકે છે", "એક મહત્વપૂર્ણ પગલું", "સારી સ્થિતિમાં છે", "મજબૂત સ્થિતિમાં છે",
    "રોકાણકારો માટે ધ્યાન ખેંચનારું", "સંતુલિત ચિત્ર રજૂ કરે છે",
    "चिंता का विषय बन सकता है", "एक महत्वपूर्ण कदम है", "अच्छी स्थिति में है",
    "मजबूत स्थिति में है", "संतुलित तस्वीर पेश करता है", "निवेशकों का ध्यान आकर्षित",
    "not only", "in today's", "it is important to remember", "caters to", "boasts a",
    "multifaceted", "holistic", "ever-changing", "rapidly evolving", "poised for", "well-equipped",
    "financial health", "bears testament", "clearly outlined in", "essential for investors to understand",
    "તદુપરાંત", "ઉલ્લેખનીય છે કે", "નોંધપાત્ર વૃદ્ધિ", "વ્યાપક પોર્ટફોલિયો", "ગતિશીલ બજાર",
    "સાક્ષી પૂરે છે", "નાણાકીય સ્વાસ્થ્યને સમજવા માટે", "પર નજર નાખવી ખૂબ જ જરૂરી છે",
    "સાબિત થઈ શકે છે", "હિતાવહ છે", "નાણાકીય સેફ્ટી", "પબ્લિક ડોમેનમાં સંપૂર્ણપણે",
    "એક પછી એક પાનાં", "અંદાજ બાંધવો", "જોખમી સાબિત", "રોકાણકારોએ સાવચેત રહેવું",
    "સમજી વિચારીને નિર્ણય", "આવનારા સમયમાં ખબર પડશે", "જાતે જ તપાસી લેવા",
    "साबित हो सकता है", "हितकर है", "पब्लिक डोमेन में पूरी तरह", "सोच-समझकर फैसला",
    "आने वाले समय में पता चलेगा", "खुद जांच लेना",
    "સમજવી રોકાણકારો માટે આવશ્યક છે", "સ્પષ્ટપણે આપવામાં આવી છે", "ઓપરેશન્સને વિસ્તાર્યા છે",
    "મજબૂત બજાર પ્રદર્શન", "સમયાંતરે અસર જોવા મળી છે",
    "गौरतलब है कि", "ध्यान देने वाली बात", "इसके अतिरिक्त", "उल्लेखनीय वृद्धि", "व्यापक पोर्टफोलियो", "तेजी से बदलते",
    "साक्षी है", "वित्तीय स्वास्थ्य को समझने के लिए", "नजर डालना बहुत जरूरी है",
    "निवेशकों के लिए समझना आवश्यक है", "स्पष्ट रूप से दी गई है", "ऑपरेशंस का विस्तार किया है", "मजबूत बाजार प्रदर्शन",
    "முடிவாக கூறினால்", "குறிப்பிடத்தக்கது என்னவென்றால்", "குறிப்பாக கூற வேண்டுமானால்", "இந்த கட்டுரையில்",
    "ముగింపులో", "గమనించదగిన విషయం ఏమిటంటే", "ముఖ్యంగా చెప్పాలంటే", "ఈ వ్యాసంలో",
]

STRICT_HUMAN_WRITING_MANDATE = """
STRICT 100% HUMAN-WRITTEN JOURNALISM MANDATE (ADSENSE, GOOGLE DISCOVER, GOOGLE NEWS & SEARCH CONSOLE FIRST):
- WRITE LIKE A REAL SENIOR INDIAN FINANCIAL JOURNALIST (Mint / Economic Times / Divya Bhaskar / Gujarat Samachar / Dainik Bhaskar) writing an original editorial piece by hand — NEVER robotic, NEVER textbook, NEVER translated-sounding.
- FIRST SENTENCE = REAL STORY OR DIRECT CONSUMER IMPACT (ZERO GENERIC INTROS!):
  * NEVER start with "XYZ Limited is a leading Indian company..." or "In today's banking world...".
  * Start directly with the sharpest verified number, financial turning point, or exact rule change affecting a real person's wallet, EMI, FD, card, or IPO decision.
- EXPLAIN THE REAL MEANING BEHIND THE NUMBERS:
  * Do not merely read out table rows. Connect revenue to profit/loss, borrowings to net worth, and IPO fund usage to actual business execution — strictly using ONLY verified figures from the provided data.
  * For Banking/RBI news: spell out plainly in sentence 1 what changes for an ordinary Indian account holder, home-loan borrower, FD depositor, or credit card user.
- 100% NATURAL NATIVE HUMAN PROSE (ZERO LITERAL TRANSLATION!):
  * Gujarati: Crisp, everyday Divya Bhaskar / Gujarat Samachar journalism (ધંધો, ટર્નઓવર, કમાણી, ચોખ્ખો નફો, ખોટ, નેટ વર્થ, દેવું, હપ્તો, વ્યાજ દર, ખાતેદાર). Short, direct sentences. Zero preachy gyaan or stiff AI phrases ("તદુપરાંત", "ઉલ્લેખનીય છે કે", "સાબિત થઈ શકે છે", "હિતાવહ છે", "વધુમાં જણાવીએ તો", "આ લેખમાં આપણે", "ચાલો જાણીએ").
  * Hindi: Fluent, direct Indian business-newspaper Hindi (कारोबार, कमाई, शुद्ध मुनाफा, घाटा, कर्ज, किस्त, ब्याज दर, खाताधारक). Zero stiff AI calques ("गौरतलब है कि", "इसके अलावा,", "यह ध्यान देने योग्य है कि", "इस लेख में हम").
  * Tamil & Telugu: Natural contemporary Chennai/Hyderabad financial journalism — never bookish or word-for-word translated from English.
- NATURAL HUMAN RHYTHM:
  * Vary sentence lengths naturally (mix crisp 7–11 word sentences with clear 15–21 word explanations).
  * Keep every paragraph compact (2–3 sentences, separated by \n\n).
  * NEVER start 3 consecutive sentences with the same opening words. NEVER number headings ("1. ...", "2. ...").
  * Use normal commas and full stops (maximum 1–2 em-dashes across the entire piece).
- ABSOLUTE ZERO AI / BOT / THIRD-PARTY FOOTPRINT:
  * NEVER mention AI, bots, automation, scripts, LLMs, RSS feeds, InvestorGain, Chittorgarh, IPOWatch, IPOPlatform, Zerodha, Angel One, or unofficial GMP rumours.
- BALANCED, PRACTICAL CLOSING:
  * End calmly by putting the verified strengths next to real risks or next steps for the reader — ZERO "Buy/Apply/Avoid" SEBI-unsafe advice and ZERO preachy boilerplate.
""".strip()

AUTO_REPLACE_CLICHES = [
    (r"\btestament to\b", "reflection of"),
    (r"\bpaving the way for\b", "opening room for"),
    (r"\bgame-changer\b", "key shift"),
    (r"\bdelve into\b", "look at"),
    (r"\bin a significant development,?\s*", ""),
    (r"\bin a major development,?\s*", ""),
    (r"\bit is worth noting that\b", ""),
    (r"\bit is crucial to note that\b", ""),
    (r"\bin conclusion,?\s*", ""),
    (r"\bin summary,?\s*", ""),
    (r"\blooking ahead,?\s*", ""),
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
    "en": "The English version of this article is being reviewed by our editorial desk and will be live shortly.",
    "gu": "આ લેખનું ગુજરાતી સંસ્કરણ હાલ એડિટોરિયલ ચકાસણી હેઠળ છે અને થોડી જ મિનિટોમાં અહીં ઉપલબ્ધ થઈ જશે.",
    "hi": "इस लेख का हिन्दी संस्करण अभी संपादकीय समीक्षा में है और कुछ ही मिनटों में यहाँ उपलब्ध होगा।",
    "ta": "இந்தக் கட்டுரையின் தமிழ் பதிப்பு தற்போது ஆசிரியர் குழுவின் சரிபார்ப்பில் உள்ளது; விரைவில் இங்கே வெளியாகும்.",
    "te": "ఈ కథనం యొక్క తెలుగు వెర్షన్ ప్రస్తుతం ఎడిటోరియల్ పరిశీలనలో ఉంది; కొద్ది నిమిషాల్లో ఇక్కడ అందుబాటులో ఉంటుంది.",
}

LANG_UI = {
    "en": {
        "name": "English", "btn": "English", "in_lang": "en-IN",
        "font_css": "'Inter', -apple-system, BlinkMacSystemFont, sans-serif",
        "updated_lbl": "Updated", "byline_lbl": "By",
        "source_lbl": "Official Company Filings, RBI & Bank Disclosures",
        "also_read": "Also Read on Market Munafa",
        "disclaimer_lbl": "Editorial Note",
        "disclaimer_txt": "This article on Market Munafa is written purely for informational and educational reading based on official company filings, RBI notices, and bank disclosures. It is not SEBI-registered investment or financial advice.",
        "q_prefix": "Q:",
        "links": [
            ("/orders", "Corporate Order Tracker"),
            ("/results", "Quarterly Financial Results"),
            ("/tools", "Free Financial & SIP Calculators"),
        ],
    },
    "gu": {
        "name": "Gujarati", "btn": "ગુજરાતી", "in_lang": "gu-IN",
        "font_css": "'Inter', 'Noto Sans Gujarati', sans-serif",
        "updated_lbl": "અપડેટ", "byline_lbl": "લેખક",
        "source_lbl": "સત્તાવાર કંપની દસ્તાવેજો, RBI અને બેન્ક જાહેરાતો",
        "also_read": "Market Munafa પર વધુ વાંચો",
        "disclaimer_lbl": "નોંધ",
        "disclaimer_txt": "Market Munafa પરનો આ લેખ સત્તાવાર કંપની ફાઈલિંગ, RBI નોટિસ અને બેન્ક જાહેરાતોના આધારે માત્ર માહિતી અને અભ્યાસ માટે લખાયેલો છે. આ કોઈ SEBI-રજિસ્ટર્ડ રોકાણ કે નાણાકીય સલાહ નથી.",
        "q_prefix": "પ્ર:",
        "links": [
            ("/orders", "કોર્પોરેટ ઓર્ડર ટ્રેકર"),
            ("/results", "ક્વાર્ટરલી રિઝલ્ટ્સ"),
            ("/tools", "ફ્રી ફાઇનાન્શિયલ અને SIP કેલ્ક્યુલેટર"),
        ],
    },
    "hi": {
        "name": "Hindi", "btn": "हिन्दी", "in_lang": "hi-IN",
        "font_css": "'Inter', 'Noto Sans Devanagari', sans-serif",
        "updated_lbl": "अपडेट", "byline_lbl": "लेखक",
        "source_lbl": "आधिकारिक कंपनी दस्तावेज़, RBI और बैंक घोषणाएं",
        "also_read": "Market Munafa पर यह भी पढ़ें",
        "disclaimer_lbl": "संपादकीय नोट",
        "disclaimer_txt": "Market Munafa का यह लेख आधिकारिक कंपनी फाइलिंग, RBI नोटिस और बैंक घोषणाओं के आधार पर केवल जानकारी और अध्ययन के लिए लिखा गया है। यह कोई SEBI-रजिस्टर्ड निवेश सलाह नहीं है।",
        "q_prefix": "प्र:",
        "links": [
            ("/orders", "कॉर्पोरेट ऑर्डर ट्रैकर"),
            ("/results", "तिमाही नतीजे डैशबोर्ड"),
            ("/tools", "फ्री फाइनेंशियल और SIP कैलकुलेटर"),
        ],
    },
    "ta": {
        "name": "Tamil", "btn": "தமிழ்", "in_lang": "ta-IN",
        "font_css": "'Inter', 'Noto Sans Tamil', sans-serif",
        "updated_lbl": "புதுப்பிப்பு", "byline_lbl": "எழுதியவர்",
        "source_lbl": "அதிகாரப்பூர்வ நிறுவன ஆவணங்கள், RBI & வங்கி அறிவிப்புகள்",
        "also_read": "Market Munafa-வில் மேலும் படிக்க",
        "disclaimer_lbl": "குறிப்பு",
        "disclaimer_txt": "Market Munafa-வின் இந்தக் கட்டுரை அதிகாரப்பூர்வ நிறுவன ஆவணங்கள், RBI மற்றும் வங்கி அறிவிப்புகளின் அடிப்படையில் தகவல் நோக்கத்திற்காக மட்டுமே எழுதப்பட்டது. இது SEBI முதலீட்டு ஆலோசனை அல்ல.",
        "q_prefix": "கே:",
        "links": [
            ("/orders", "கார்ப்பரேட் ஆர்டர் டிராக்கர்"),
            ("/results", "காலாண்டு நிதி முடிவுகள்"),
            ("/tools", "இலவச நிதி கால்குலேட்டர்கள்"),
        ],
    },
    "te": {
        "name": "Telugu", "btn": "తెలుగు", "in_lang": "te-IN",
        "font_css": "'Inter', 'Noto Sans Telugu', sans-serif",
        "updated_lbl": "అప్‌డేట్", "byline_lbl": "రచయిత",
        "source_lbl": "అధికారిక కంపెనీ పత్రాలు, RBI & బ్యాంక్ ప్రకటనలు",
        "also_read": "Market Munafa లో మరిన్ని కథనాలు",
        "disclaimer_lbl": "గమనిక",
        "disclaimer_txt": "Market Munafa లోని ఈ కథనం అధికారిక కంపెనీ ఫైలింగ్స్, RBI మరియు బ్యాంక్ ప్రకటనల ఆధారంగా కేవలం సమాచారం కోసం మాత్రమే రాయబడింది. ఇది SEBI పెట్టుబడి సలహా కాదు.",
        "q_prefix": "ప్ర:",
        "links": [
            ("/orders", "కార్పొరేట్ ఆర్డర్ ట్రాకర్"),
            ("/results", "త్రైమాసిక ఫలితాల డాష్‌బోర్డ్"),
            ("/tools", "ఉచిత ఫైనాన్షియల్ కాలిక్యులేటర్లు"),
        ],
    },
}

# 5 Distinct Natural Editorial Styles & Layouts (Zero Repetitive Template Footprint)
HUMAN_FORMATS = [
    {
        "id": "WIRE_DISPATCH",
        "name": "Direct Mumbai Financial Desk",
        "en_voice": "Write like a sharp Mumbai financial reporter filing a clean editorial piece. Put the single biggest verified fact in the first 15 words. Short, direct 10-18 word sentences; zero filler.",
        "gu_voice": "સીધો ગુજરાતી બિઝનેસ રિપોર્ટર અંદાજ — કોઈ લાંબી પ્રસ્તાવના વગર પહેલા જ વાક્યમાં સૌથી મોટો આંકડો કે નિર્ણય અને સીધી સ્પષ્ટ વાત.",
        "hi_voice": "सीधा भारतीय बिज़नेस रिपोर्टर अंदाज — बिना लंबी भूमिका के पहले ही वाक्य में सबसे बड़ा आंकड़ा या फैसला और सीधी साफ बात।",
        "ta_voice": "நேரடி நிதி செய்தி அறை நடை — முதல் வரியிலேயே முக்கிய எண்ணையோ அறிவிப்பையோ தெளிவாகக் கூறுங்கள்.",
        "te_voice": "నేరుగా ఫైనాన్షియల్ న్యూస్‌రూమ్ శైలి — మొదటి వాక్యంలోనే ప్రధాన అంశాన్ని సూటిగా చెప్పండి.",
        "box_labels": {
            "en": ("Editorial Brief", "Key Facts at a Glance", "Common Reader Questions"),
            "gu": ("મુખ્ય સાર", "એક નજરમાં મહત્વની વાતો", "વાચકોના સામાન્ય પ્રશ્નો"),
            "hi": ("मुख्य सार", "एक नज़र में अहम बातें", "पाठकों के आम सवाल"),
            "ta": ("முக்கிய சுருக்கம்", "முக்கிய விவரங்கள்", "பொதுவான கேள்விகள்"),
            "te": ("ముఖ్య సారాంశం", "ఒక్క చూపులో ప్రధాన అంశాలు", "సాధారణ ప్రశ్నలు"),
        },
    },
    {
        "id": "ANALYST_NOTEBOOK",
        "name": "Grounded Research Notebook",
        "en_voice": "Write like a seasoned Indian financial editor walking a smart reader through the numbers over morning tea. Explain what the figures mean in plain terms without giving advice.",
        "gu_voice": "અનુભવી ફાઇનાન્સ એડિટરની નોટબુક જેવો શાંત અને પ્રેક્ટિકલ અંદાજ — આંકડા પાછળનું અસલી ચિત્ર સરળ ગુજરાતીમાં સમજાવો.",
        "hi_voice": "अनुभवी फाइनेंस एडिटर की नोटबुक जैसा शांत और व्यावहारिक अंदाज — आंकड़ों के पीछे की असली तस्वीर सरल हिन्दी में समझाएं।",
        "ta_voice": "அனுபவமுள்ள நிதி ஆய்வாளரின் குறிப்பு நடை — எண்களின் பின்னால் உள்ள உண்மை நிலவரத்தை நிதானமாக விளக்குங்கள்.",
        "te_voice": "అనుభవజ్ఞుడైన ఫైనాన్స్ ఎడిటర్ నోట్‌బుక్ శైలి — గణాంకాల వెనుక ఉన్న అసలు అర్థాన్ని సరళంగా వివరించండి.",
        "box_labels": {
            "en": ("Editor's Note", "Points Worth Checking", "Reader Q&A"),
            "gu": ("એડિટર નોટ", "તપાસવા જેવા મુખ્ય મુદ્દા", "પ્રશ્નો અને જવાબો"),
            "hi": ("एडिटर नोट", "जांचने लायक मुख्य बातें", "सवाल-जवाब"),
            "ta": ("ஆசிரியர் குறிப்பு", "கவனிக்க வேண்டிய புள்ளிகள்", "கேள்வி-பதில்"),
            "te": ("ఎడిటర్ నోట్", "గమనించాల్సిన అంశాలు", "ప్రశ్నలు-సమాధానాలు"),
        },
    },
    {
        "id": "QA_BRIEFING",
        "name": "Conversational Reader Q&A",
        "en_voice": "Write directly to an Indian reader's practical questions. Use natural, direct headings and answer the core question right in the first sentence of every section.",
        "gu_voice": "સામાન્ય વાચકના મનમાં ઊઠતા સીધા સવાલોના સ્પષ્ટ જવાબ આપતો સંવાદ અંદાજ — દરેક વિભાગના પહેલા જ વાક્યમાં સીધો જવાબ આપો.",
        "hi_voice": "आम पाठक के मन में उठने वाले सीधे सवालों के साफ जवाब देने वाली संवादात्मक शैली — हर हिस्से के पहले ही वाक्य में सीधा जवाब दें।",
        "ta_voice": "சாமானிய வாசகரின் கேள்விகளுக்கு நேரடியாகப் பதிலளிக்கும் தெளிவான நடை.",
        "te_voice": "సాధారణ పాఠకుడి ప్రశ్నలకు సూటిగా సమాధానమిచ్చే సంభాషణ శైలి.",
        "box_labels": {
            "en": ("Quick Summary", "What Matters Most", "Quick Q&A"),
            "gu": ("ટૂંકો સાર", "સૌથી મહત્વના મુદ્દા", "ઝડપી સવાલ-જવાબ"),
            "hi": ("संक्षिप्त सार", "सबसे ज़रूरी बातें", "फटाफट सवाल-जवाब"),
            "ta": ("சுருக்கமாக", "முக்கியமானவை", "விரைவான கேள்வி-பதில்"),
            "te": ("సంక్షిప్తంగా", "ముఖ్యమైన విషయాలు", "త్వరిత ప్రశ్నలు"),
        },
    },
    {
        "id": "DATA_FIRST_DESK",
        "name": "Numbers-First Editorial Feature",
        "en_voice": "Write in a sharp data-journalism voice. Lead every paragraph with verified numbers, dates, or official rules paired with plain everyday explanation.",
        "gu_voice": "આંકડા-આધારિત રિપોર્ટિંગ અંદાજ — દરેક ફકરાની શરૂઆત ચોક્કસ આંકડા, તારીખ કે સત્તાવાર નિયમથી કરો અને રોજબરોજની ગુજરાતીમાં અર્થ સમજાવો.",
        "hi_voice": "डेटा-आधारित रिपोर्टिंग अंदाज — हर पैराग्राफ की शुरुआत सटीक आंकड़ों, तारीख या आधिकारिक नियम से करें और आम बोलचाल की हिन्दी में मतलब समझाएं।",
        "ta_voice": "தரவு இதழியல் நடை — துல்லியமான எண்கள் மற்றும் தேதிகளை முன்னிலைப்படுத்தி எளிய தமிழில் எழுதுங்கள்.",
        "te_voice": "డేటా జర్నలిజం శైలి — ఖచ్చితమైన గణాంకాలు మరియు తేదీలను ముందుంచి సరళమైన తెలుగులో రాయండి.",
        "box_labels": {
            "en": ("Numbers First", "Key Highlights", "Frequently Asked Questions"),
            "gu": ("મુખ્ય આંકડા", "ખાસ હાઈલાઈટ્સ", "વારંવાર પૂછાતા પ્રશ્નો"),
            "hi": ("मुख्य आंकड़े", "प्रमुख हाइलाइट्स", "अक्सर पूछे जाने वाले सवाल"),
            "ta": ("முக்கிய எண்கள்", "சிறப்பம்சங்கள்", "அடிக்கடி கேட்கப்படும் கேள்விகள்"),
            "te": ("ముఖ్య గణాంకాలు", "ప్రధాన అంశాలు", "తరచుగా అడిగే ప్రశ్నలు"),
        },
    },
    {
        "id": "COMPACT_BULLETIN",
        "name": "Crisp 2-Minute Reader Digest",
        "en_voice": "Write for a busy reader who wants complete clarity in 2 minutes. Tight 2-sentence paragraphs, concrete names, dates and figures, zero padding.",
        "gu_voice": "વ્યસ્ત વાચક માટે ૨ મિનિટમાં પૂરું ચિત્ર સ્પષ્ટ કરતું મુદ્દાસર લખાણ — ટૂંકા ૨-વાક્યના ફકરા અને નક્કર માહિતી.",
        "hi_voice": "व्यस्त पाठक के लिए 2 मिनट में पूरी तस्वीर साफ करने वाला सटीक लेख — छोटे 2-वाक्य के पैराग्राफ और ठोस जानकारी।",
        "ta_voice": "2 நிமிடங்களில் முழு விவரத்தையும் தெளிவாகத் தரும் சுருக்கமான கட்டுரை நடை.",
        "te_voice": "2 నిమిషాల్లో పూర్తి స్పష్టత ఇచ్చే సూటిగా ఉండే కథన శైలి.",
        "box_labels": {
            "en": ("In Short", "Quick Checkpoints", "Quick Answers"),
            "gu": ("ટૂંકમાં", "ઝડપી ચેકપોઇન્ટ્સ", "ઝડપી જવાબો"),
            "hi": ("संक्षेप में", "क्विक चेकपॉइंट्स", "फटाफट जवाब"),
            "ta": ("சுருக்கமாக", "முக்கிய குறிப்புகள்", "விரைவான பதில்கள்"),
            "te": ("క్లుప్తంగా", "ముఖ్య అంశాలు", "త్వరిత సమాధానాలు"),
        },
    },
]

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(message)s")
log = logging.getLogger("market_munafa_editorial")

# ==========================================
# 2. RATE LIMITER, SQLITE & CORE HELPERS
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


# ==========================================
# 3. HTTP / NSE / BSE / YAHOO / RSS FETCHERS
# ==========================================
HTTP_HEADERS = {

# ==========================================
# 3. HTTP, RSS & PDF UTILITIES
# ==========================================
"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
    "Accept": "application/json, application/rss+xml, application/xml, text/xml, text/html, */*",
    "Accept-Language": "en-IN,en;q=0.9",
}


def http_get(url, headers=None, timeout=15):
    hdrs = dict(HTTP_HEADERS)
    u_low = str(url or "").lower()
    if "nseindia.com" in u_low:
        hdrs["Referer"] = "https://www.nseindia.com/"
    elif "bseindia.com" in u_low:
        hdrs["Referer"] = "https://www.bseindia.com/"
        hdrs["Origin"] = "https://www.bseindia.com"
    elif u_low.split("?")[0].endswith(".pdf"):
        try:
            p_u = urllib.parse.urlparse(str(url))
            if p_u.scheme and p_u.netloc:
                hdrs["Referer"] = f"{p_u.scheme}://{p_u.netloc}/"
        except Exception:
            pass
        hdrs["Accept"] = "application/pdf,application/octet-stream,*/*;q=0.8"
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


def _sanitize_verified_financial_table(raw_tbl):
    """
    STRICT UPCOMING-IPO NUMERIC SANITIZER:
    Cleans and verifies 3-year financial table rows before they ever reach the article or HTML table.
      - Rejects estimated / approximate / projected / garbage figures.
      - Requires a real fiscal period label (FY22-FY27, 2022-2027, Mar/Sep/Dec/Jun, 6M/9M).
      - Rejects rows with zero real numeric values.
    """
    if not isinstance(raw_tbl, list):
        return []
    speculative_re = re.compile(r"\b(approx|est\.?|estimated|expected|projected|forecast|roughly|around|tba|n/?a|nil|unknown)\b|~", flags=re.I)
    valid_period_re = re.compile(r"\b(fy\s*(?:20)?2[1-9]|202[1-9]|mar|sep|dec|jun|h[12]|9m|6m|q[1-4])\b", flags=re.I)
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

    for row in raw_tbl[:4]:
        if not isinstance(row, dict):
            continue
        per = " ".join(str(row.get("period") or "").split()).strip()[:28]
        if not per or not valid_period_re.search(per):
            continue
        pk = re.sub(r"[^a-z0-9]", "", per.lower())
        if pk in seen_periods:
            continue
        rec = {
            "period": per,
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
    return clean_rows


def _extract_company_website_from_text(text, company_name=""):
    """Finds an official company website URL inside an official filing snippet (strictly blocking third-party/aggregator domains)."""
    for m in re.finditer(r"(?:https?://)?(?:www\.)?([a-z0-9][a-z0-9\-]{2,40}\.(?:com|in|co\.in|org|net|io))\b", str(text or ""), flags=re.I):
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


def _is_ipo_already_published(company_name, review_slug, registry):
    """Returns (True, matched_ref) if this IPO has ALREADY been reviewed/published on the live website or SQLite DB."""
    if not registry:
        return False, ""
    r_slug = str(review_slug or "").strip().lower()
    if r_slug and r_slug in registry["exact_slugs"]:
        return True, f"exact slug '{r_slug}'"

    core_key, _ = _normalize_ipo_brand_key(company_name)
    all_w, distinctive = _extract_company_brand_tokens(company_name)
    slug_stem = re.sub(r"-ipo-review$", "", r_slug).strip("-")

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


def mark_ipo_queue_item_published(slug_or_company, live_url="", published_langs=None, all_complete=True):
    items = _load_ipo_queue_raw()
    if not items:
        return
    target = str(slug_or_company or "").strip().lower()
    changed = False
    for it in items:
        if not isinstance(it, dict):
            continue
        it_slug = str(it.get("slug") or "").strip().lower()
        it_comp = str(it.get("company") or "").strip().lower()
        if target and (target == it_slug or target == f"{it_slug}-ipo-review" or target == it_comp or (it_slug and it_slug in target)):
            if all_complete:
                it["status"] = "published"
                it["published_at"] = get_ist_now().isoformat(timespec="seconds")
                it.pop("force", None)
            else:
                it["status"] = "pending"
                it["force"] = True
            if published_langs is not None:
                it["published_langs"] = list(published_langs)
            if live_url:
                it["live_url"] = live_url
            changed = True
    if changed:
        _save_ipo_queue_raw(items)
        if all_complete:
            log.info("✅ Marked '%s' as published (all languages complete) in %s.", slug_or_company, IPO_QUEUE_FILE)
        else:
            log.info("⏳ Kept '%s' as pending in %s (%s live; remaining languages will finish on next run).", slug_or_company, IPO_QUEUE_FILE, "/".join(x.upper() for x in (published_langs or [])))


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


def _extract_indas_summary_table_from_text(pl_text, bs_text):
    """
    Deterministic Python fallback extractor for Ind-AS Restated Consolidated Financial Statements
    (DRHP / UDRHP / RHP / Addendum / Annual Reports in Rs. millions, Rs. lakhs, or Rs. crores).
    Extracts exact Period headers (e.g., H1 FY27, FY26, FY25, FY24), Revenue from operations,
    Total income, Restated Profit/(Loss), Total assets, Net Worth / Total Equity, and Borrowings.
    """
    pl_clean = " ".join(str(pl_text or "").split())
    bs_clean = " ".join(str(bs_text or "").split())
    if len(pl_clean) < 120 and len(bs_clean) < 120:
        return []

    def _detect_unit_divisor(txt):
        low = txt[:900].lower()
        if re.search(r"(?:rs\.?|₹|inr)\s*(?:in\s*)?millions?|all\s+amounts\s+in\s*(?:rs\.?|₹|inr)?\s*millions?", low):
            return 10.0  # 10 million = 1 Crore
        if re.search(r"(?:rs\.?|₹|inr)\s*(?:in\s*)?lakhs?|all\s+amounts\s+in\s*(?:rs\.?|₹|inr)?\s*lakhs?", low):
            return 100.0  # 100 lakh = 1 Crore
        if re.search(r"(?:rs\.?|₹|inr)\s*(?:in\s*)?crores?|all\s+amounts\s+in\s*(?:rs\.?|₹|inr)?\s*crores?", low):
            return 1.0
        return 1.0

    def _parse_periods_from_header(txt):
        hdr = txt[:1100]
        periods = []
        # Match full column dates like "September 30, 2026" or "March 31, 2026"
        for m in re.finditer(r"\b(September|Sep|June|Jun|December|Dec|March|Mar)\s+3[01],?\s+(202[1-8])\b", hdr, flags=re.I):
            mon = m.group(1).lower()[:3]
            yr = int(m.group(2))
            if mon == "mar":
                lbl = f"FY{str(yr)[-2:]}"
            elif mon == "sep":
                lbl = f"H1 FY{str(yr + 1)[-2:]}"
            elif mon == "dec":
                lbl = f"9M FY{str(yr + 1)[-2:]}"
            else:
                lbl = f"Q1 FY{str(yr + 1)[-2:]}"
            if lbl not in periods:
                periods.append(lbl)
        if len(periods) >= 2:
            return periods[:5]
        # Fallback: FY26 / FY25 / FY24 / H1 FY27
        for m in re.finditer(r"\b((?:H[12]\s*|9M\s*|6M\s*)?FY\s*(?:20)?2[1-8])\b", hdr, flags=re.I):
            lbl = " ".join(m.group(1).upper().split())
            if lbl not in periods:
                periods.append(lbl)
        return periods[:5]

    def _grab_row_values(txt, row_patterns, n_cols):
        if not txt or n_cols < 2:
            return []
        for pat in row_patterns:
            m = re.search(pat, txt, flags=re.I)
            if not m:
                continue
            tail = txt[m.end(): m.end() + 260]
            # Strip optional single Note number right after row label (e.g., "Revenue from operations 20 48,887.11 ...")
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
                return parsed
        return []

    pl_periods = _parse_periods_from_header(pl_clean)
    bs_periods = _parse_periods_from_header(bs_clean)
    periods = pl_periods if len(pl_periods) >= len(bs_periods) else bs_periods
    if len(periods) < 2:
        return []

    pl_div = _detect_unit_divisor(pl_clean)
    bs_div = _detect_unit_divisor(bs_clean)

    rev_vals = _grab_row_values(pl_clean, [r"\brevenue\s+from\s+operations\b"], len(pl_periods))
    inc_vals = _grab_row_values(pl_clean, [r"\btotal\s+income(?:\s*\([ivx]+\))?\b"], len(pl_periods))
    pat_vals = _grab_row_values(
        pl_clean,
        [
            r"\brestated\s+profit\s*/\s*\(loss\)\s*\(ix\)[^\d\(\)]{0,30}",
            r"\brestated\s+profit\s*/\s*\(loss\)\s+for\s+the\s+(?:period|year)(?!\s+from\s+discontinued)[^\d\(\)]{0,30}",
            r"\brestated\s+profit\s*/\s*\(loss\)\s+from\s+continuing\s+operations\s*\(vii\)[^\d\(\)]{0,30}",
            r"\bprofit\s*/?\s*\(?loss\)?\s+after\s+tax\b",
            r"\bprofit\s+for\s+the\s+(?:period|year)\b",
        ],
        len(pl_periods),
    )

    ast_vals = _grab_row_values(bs_clean, [r"\btotal\s+assets\b"], len(bs_periods))
    eq_vals = _grab_row_values(
        bs_clean,
        [
            r"\bequity\s+attributable\s+to\s+owners\s+of\s+the\s+company\b",
            r"\btotal\s+equity\b",
            r"\bnet\s+worth\b",
        ],
        len(bs_periods),
    )
    dbt_vals = _grab_row_values(bs_clean, [r"\btotal\s+borrowings\b"], len(bs_periods))
    zero_debt_explicit = bool(re.search(r"does\s+not\s+have\s+any\s+(?:outstanding\s+)?(?:borrowings|loans)|did\s+not\s+have\s+any\s+debt", f"{pl_clean} {bs_clean}", flags=re.I))

    def _fmt_cr(v, div):
        if v is None:
            return "-"
        cr = v / div
        return f"-₹{abs(cr):,.2f} Cr" if cr < 0 else f"₹{cr:,.2f} Cr"

    pl_idx_map = {p: i for i, p in enumerate(pl_periods)}
    bs_idx_map = {p: i for i, p in enumerate(bs_periods)}

    # Keep up to 4 most relevant periods (prefer latest H1 + 3 full FYs, skipping comparative prior H1 if 5 columns exist)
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


def _extract_raw_pdf_dossier_from_bytes(pdf_bytes, max_scan_pages=160, source_label=""):
    """
    Smart, Scored 3-Layer IPO PDF Reader (DRHP / UDRHP / RHP / Addendum / Annual Report / MCA Form MGT-7):
      1) Reads first 28 pages + Table-of-Contents (TOC) jump targets (MD&A, Business Overview,
         Objects of Issue, Basis for Offer Price, History, Risk Factors) within a fast 35s cap.
      2) SCORES & RANKS pages so real numeric Financial Statement pages (Balance Sheet + Statement
         of Profit & Loss + MD&A Financial Summary) ALWAYS outrank Cover Page / Auditor boilerplate!
      3) Also extracts PDF AcroForm fields + Adobe LiveCycle XFA XML for MCA Form MGT-7 filings.
    """
    if not pdf_bytes or _PdfReader is None or pdf_bytes[:4] != b"%PDF":
        return {"source": source_label, "raw_sections": {}, "cover": "", "website": "", "registrar": "", "lot_size": 0, "mgt7_row": None, "indas_rows": [], "form_fields": ""}

    scored_buckets = {
        "business_and_history": [],
        "promoters_and_strengths": [],
        "objects_of_issue": [],
        "three_year_financials": [],
        "balance_sheet_and_debt": [],
        "risk_factors": [],
        "future_plans": [],
    }
    cover_parts = []
    all_page_texts = []
    out_meta = {"website": "", "registrar": "", "lot_size": 0}
    form_fields_blob = ""
    t0 = time.monotonic()

    try:
        reader = _PdfReader(io.BytesIO(pdf_bytes))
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

        # Discover TOC jump pages from first 6 pages (huge win for 100-500 page DRHPs & Addendums!)
        toc_blob = " ".join(page_cache.get(i, "") for i in range(min(6, num_pages)))
        toc_jumps = []
        seen_idx = set(page_cache.keys())
        for m in re.finditer(
            r"(management['’]?s\s+discussion|business\s+overview|our\s+business|objects\s+of\s+the|"
            r"basis\s+for\s+offer|financial\s+(?:information|statements?|summary|performance)|"
            r"restated\s+consolidated|risk\s+factors|history\s+and\s+certain|our\s+promoters)"
            r"[^0-9]{0,95}(\d{1,3})\b",
            toc_blob,
            flags=re.I,
        ):
            pg_ref = int(m.group(2))
            if 1 <= pg_ref < num_pages:
                for off in (0, 2, 3, 4, 5, 6, 8, 9):
                    cand = pg_ref + off
                    if 0 <= cand < num_pages and cand not in seen_idx:
                        seen_idx.add(cand)
                        toc_jumps.append(cand)

        for idx in toc_jumps[:35]:
            if (time.monotonic() - t0) > 32.0:
                break
            raw_t = (reader.pages[idx].extract_text() or "").strip()
            if raw_t:
                page_cache[idx] = " ".join(raw_t.split())

        # Scan remaining pages if small/medium PDF and time remains
        if num_pages <= max_scan_pages and (time.monotonic() - t0) < 28.0:
            for idx in range(num_pages):
                if idx in page_cache:
                    continue
                if (time.monotonic() - t0) > 34.0:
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
                cover_parts.append(clean[:1150])
            if idx < 22 and not out_meta["website"]:
                out_meta["website"] = _extract_company_website_from_text(clean)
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

            # 1. SCORED PROFIT & LOSS / 3-YEAR FINANCIALS (Numeric tables crush cover/auditor boilerplate!)
            pl_score = 0
            if re.search(r"statement\s+of\s+profit\s+and\s+loss|summary\s+of\s+our\s+financial\s+performance|key\s+highlights\s+of\s+our\s+financial", low):
                pl_score += 70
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
            if re.search(r"statement\s+of\s+assets\s+and\s+liabilities|\bbalance\s+sheet\b", low):
                bs_score += 75
            if re.search(r"\btotal\s+assets\b", low):
                bs_score += 45
            if re.search(r"\b(equity\s+attributable\s+to\s+owners|total\s+equity|net\s+worth|reserves\s+and\s+surplus)\b", low):
                bs_score += 40
            if re.search(r"\b(total\s+current\s+liabilities|total\s+non-?current\s+assets|total\s+borrowings|paid[- ]?up\s+share\s+capital)\b", low):
                bs_score += 30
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

    except Exception as exc:
        log.warning("Uploaded PDF parse warning (%s): %s", source_label or "pdf", exc)

    # Sort each bucket by highest relevance score and take top 2-3 pages cleanly!
    final_sections = {}
    cap_map = {
        "three_year_financials": (3, 9500),
        "balance_sheet_and_debt": (2, 7500),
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

    if form_fields_blob:
        final_sections["three_year_financials"] = (f"[PDF FORM/XFA DATA] {form_fields_blob[:2600]} | " + final_sections.get("three_year_financials", ""))[:9500]

    return {
        "source": source_label,
        "cover": " ".join(cover_parts)[:2200],
        "raw_sections": final_sections,
        "website": out_meta["website"],
        "registrar": out_meta["registrar"],
        "lot_size": out_meta["lot_size"],
        "form_fields": form_fields_blob[:2800],
        "mgt7_row": mgt7_row,
        "indas_rows": indas_rows,
    }


def _extract_structured_ipo_dossier_from_pdf_text(company_name, pdf_dossier):
    """
    Uses standard AI JSON extraction (ZERO paid Google Search!) to structure exact verified
    numbers, 3-year + H1 financial table (converting Rs. in millions / lakhs cleanly to ₹ Cr),
    business model, strengths, risks, objects of issue & future plans strictly from the uploaded PDFs!
    Uses strictly `GEMINI_MODEL` (gemini-3.5-flash-lite) — Python Ind-AS & MGT-7 extractors handle table backup at zero AI cost.
    """
    raw_blob = json.dumps(pdf_dossier, ensure_ascii=False)[:32000]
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
- If the PDF states the company has ZERO outstanding borrowings/debt, put `"₹0 Cr"` in `borrowings`.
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
  "financial_summary_text": "Detailed factual paragraph summarizing H1/latest & last 3 years Total Income, Operating Revenue, Profit/Loss (PAT), Total Assets, Net Worth, Cash/Investments and Borrowings in ₹ Cr"
}}
"""
    raw = call_ai_json(prompt, temperature=0.05)
    parsed = parse_json_safely(raw) if raw else None
    return parsed if isinstance(parsed, dict) else {}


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

def _extract_user_webpage_dossier(page_url, source_label=""):
    """
    If the user pasted an official company/filing WEBPAGE link (instead of a direct .pdf link)
    in `ipo_queue.json`, extracts clean text, HTML financial tables, and any linked PDFs from THAT exact user-supplied link.
    """
    r = http_get(page_url, timeout=16)
    if not r or not getattr(r, "text", None):
        return {"source": source_label, "cover": "", "raw_sections": {}, "website": "", "registrar": "", "lot_size": 0, "form_fields": "", "mgt7_row": None, "indas_rows": [], "html_table_rows": []}
    html_txt = r.text
    tbl_rows = _parse_3yr_financial_tables_from_html(html_txt)
    tbl_snip = _extract_html_financial_tables_text(html_txt, max_chars=2400)
    clean_t = re.sub(r"<(script|style|noscript|nav|footer|header)[^>]*>.*?</\1>", " ", html_txt, flags=re.I | re.S)
    clean_t = " ".join(html.unescape(strip_html(clean_t)).split())
    return {
        "source": source_label or page_url,
        "cover": clean_t[:2200],
        "raw_sections": {
            "three_year_financials": (tbl_snip + " | " + clean_t[:4500])[:6500],
            "business_and_history": clean_t[:3500],
        },
        "website": page_url,
        "registrar": "",
        "lot_size": 0,
        "form_fields": "",
        "mgt7_row": None,
        "indas_rows": [],
        "html_table_rows": tbl_rows,
    }


def collect_manual_uploaded_ipo_contexts(max_items=None):
    """
    STRICT MANUAL-ONLY IPO REVIEW COLLECTOR:
    Reads ONLY pending IPOs explicitly uploaded by the user in `ipo_queue.json` (PDF files or user-supplied links)
    OR PDFs placed directly inside `ipo_pdfs/`.
    - ZERO auto-discovery from NSE, BSE, SEBI, Zerodha, Chittorgarh, InvestorGain, IPOWatch, Angel One, or Google Search.
    - If nothing is pending in `ipo_queue.json` / `ipo_pdfs/`, returns [] cleanly with 0 API calls.
    """
    limit_n = int(max_items) if (max_items is not None and int(max_items) > 0) else None
    ist_now = get_ist_now()
    queue_items = _load_ipo_queue_raw()
    published_registry = _build_published_ipo_registry()

    listed_paths = set()
    for qit in queue_items:
        if isinstance(qit, dict):
            for p in (qit.get("pdf_paths") or []):
                listed_paths.add(os.path.normpath(str(p)))
            if qit.get("pdf_path"):
                listed_paths.add(os.path.normpath(str(qit["pdf_path"])))

    if os.path.isdir(IPO_PDF_DIR):
        for root_d, _dirs, files in os.walk(IPO_PDF_DIR):
            for fn in sorted(files):
                if not fn.lower().endswith(".pdf"):
                    continue
                rel_p = os.path.normpath(os.path.join(root_d, fn))
                if rel_p in listed_paths:
                    continue
                inferred_name = re.sub(r"[_\-]+", " ", os.path.splitext(fn)[0]).strip().title()
                inferred_slug = re.sub(r"[^a-z0-9]+", "-", inferred_name.lower()).strip("-")[:48]
                queue_items.append({
                    "company": inferred_name,
                    "slug": inferred_slug,
                    "pdf_paths": [rel_p],
                    "pdf_urls": [],
                    "status": "pending",
                })

    contexts = []
    for item in queue_items:
        if not isinstance(item, dict):
            continue
        status = str(item.get("status") or "pending").strip().lower()
        if status in ("published", "done", "completed", "skipped"):
            continue
        comp_raw = str(item.get("company") or "").strip()
        if len(comp_raw) < 2:
            continue
        comp_clean = _clean_ipo_company_name(comp_raw) or comp_raw
        c_slug_base = str(item.get("slug") or "").strip().lower()
        if not c_slug_base:
            c_slug_base = re.sub(r"[^a-z0-9]+", "-", re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", comp_clean, flags=re.I).strip().lower()).strip("-")[:48]
        review_slug = c_slug_base if c_slug_base.endswith("-ipo-review") else f"{c_slug_base}-ipo-review"

        already_pub, match_reason = _is_ipo_already_published(comp_clean, review_slug, published_registry)
        live_slug_langs = set((published_registry.get("slug_langs") or {}).get(review_slug) or set())
        missing_live_langs = [lc for lc in ACTIVE_LANGS if lc not in live_slug_langs] if live_slug_langs else []
        is_incomplete_live = bool(already_pub and live_slug_langs and missing_live_langs)
        if already_pub and not item.get("force") and not is_incomplete_live:
            log.info("⏭️ Manual IPO Queue: '%s' already published in all languages (%s) — marking done.", comp_clean, match_reason)
            mark_ipo_queue_item_published(review_slug, published_langs=list(ACTIVE_LANGS), all_complete=True)
            continue
        if is_incomplete_live:
            log.info("🔄 Manual IPO Queue: '%s' is missing languages %s on live site — resuming to complete all %d languages!", comp_clean, [x.upper() for x in missing_live_langs], len(ACTIVE_LANGS))

        pdf_paths = list(item.get("pdf_paths") or [])
        if item.get("pdf_path") and item["pdf_path"] not in pdf_paths:
            pdf_paths.insert(0, item["pdf_path"])
        pdf_urls = list(item.get("pdf_urls") or [])
        if item.get("pdf_url") and item["pdf_url"] not in pdf_urls:
            pdf_urls.insert(0, item["pdf_url"])

        per_pdf_dossiers = []
        python_extracted_rows = []
        combined_meta = {"website": "", "registrar": "", "lot_size": 0}
        sources_loaded = 0

        for lp in pdf_paths[:5]:
            lp_norm = str(lp or "").strip().lstrip("/")
            if lp_norm and os.path.exists(lp_norm):
                try:
                    with open(lp_norm, "rb") as pf:
                        b_data = pf.read()
                    lbl = os.path.basename(lp_norm)
                    d = _extract_raw_pdf_dossier_from_bytes(b_data, source_label=lbl)
                    if d["cover"] or d["raw_sections"] or d.get("form_fields"):
                        sources_loaded += 1
                        per_pdf_dossiers.append(d)
                        if d.get("mgt7_row"):
                            python_extracted_rows.append(d["mgt7_row"])
                        if d.get("indas_rows"):
                            python_extracted_rows.extend(d["indas_rows"])
                        if d["website"] and not combined_meta["website"]:
                            combined_meta["website"] = d["website"]
                        if d["registrar"] and not combined_meta["registrar"]:
                            combined_meta["registrar"] = d["registrar"]
                        if d["lot_size"] and not combined_meta["lot_size"]:
                            combined_meta["lot_size"] = d["lot_size"]
                        log.info(
                            "📄 Loaded uploaded PDF for '%s': %s (%d KB | MGT7=%s | IndAS=%d rows)",
                            comp_clean, lp_norm, len(b_data) // 1024, bool(d.get("mgt7_row")), len(d.get("indas_rows") or []),
                        )
                except Exception as exc:
                    log.warning("Failed reading uploaded PDF %s: %s", lp_norm, exc)

        for pu in pdf_urls[:5]:
            pu_c = str(pu or "").strip()
            if not pu_c.startswith("http"):
                continue
            r_doc = http_get(pu_c, timeout=22)
            if r_doc and getattr(r_doc, "content", None) and r_doc.content[:4] == b"%PDF":
                lbl = urllib.parse.unquote(urllib.parse.urlparse(pu_c).path.rsplit("/", 1)[-1]) or "uploaded.pdf"
                d = _extract_raw_pdf_dossier_from_bytes(r_doc.content, source_label=lbl)
                if d["cover"] or d["raw_sections"] or d.get("form_fields"):
                    sources_loaded += 1
                    per_pdf_dossiers.append(d)
                    if d.get("mgt7_row"):
                        python_extracted_rows.append(d["mgt7_row"])
                    if d.get("indas_rows"):
                        python_extracted_rows.extend(d["indas_rows"])
                    if d["website"] and not combined_meta["website"]:
                        combined_meta["website"] = d["website"]
                    if d["registrar"] and not combined_meta["registrar"]:
                        combined_meta["registrar"] = d["registrar"]
                    if d["lot_size"] and not combined_meta["lot_size"]:
                        combined_meta["lot_size"] = d["lot_size"]
                    log.info(
                        "📄 Loaded user-provided PDF link for '%s': %s (%d KB | MGT7=%s | IndAS=%d rows)",
                        comp_clean, pu_c[:75], len(r_doc.content) // 1024, bool(d.get("mgt7_row")), len(d.get("indas_rows") or []),
                    )
            elif r_doc and getattr(r_doc, "text", None) and len(r_doc.text) > 300:
                d_web = _extract_user_webpage_dossier(pu_c, source_label=pu_c[:80])
                if d_web["cover"] or d_web["raw_sections"]:
                    sources_loaded += 1
                    per_pdf_dossiers.append(d_web)
                    if d_web.get("html_table_rows"):
                        python_extracted_rows.extend(d_web["html_table_rows"])
                    log.info("🌐 Loaded user-provided link for '%s': %s", comp_clean, pu_c[:75])
            else:
                log.warning("⚠️ Could not read user-provided link for '%s': %s", comp_clean, pu_c[:80])

        if sources_loaded == 0:
            log.warning("⚠️ Manual IPO Queue item '%s' has no readable uploaded PDF or link — skipping.", comp_clean)
            continue

        # Official Company Website strictly from user's uploaded link host or printed inside the uploaded PDF
        comp_site = _extract_official_root_from_pdf_urls(pdf_urls, comp_clean)
        if not comp_site and combined_meta.get("website") and _is_verified_company_domain(combined_meta["website"], comp_clean):
            comp_site = combined_meta["website"]

        sec_budget = {
            "three_year_financials": 6800,
            "balance_sheet_and_debt": 5500,
            "business_and_history": 3200,
            "promoters_and_strengths": 2400,
            "objects_of_issue": 2400,
            "risk_factors": 2400,
            "future_plans": 2000,
        }
        combined_payload = {
            "company": comp_clean,
            "official_website": comp_site,
            "python_extracted_financial_rows": _sanitize_verified_financial_table(python_extracted_rows),
            "uploaded_documents": [
                {
                    "file": pd.get("source", f"doc_{i+1}"),
                    "cover": (pd.get("cover") or "")[:1500],
                    "form_fields": (pd.get("form_fields") or "")[:1800],
                    "sections": {k: v[: sec_budget.get(k, 2200)] for k, v in (pd.get("raw_sections") or {}).items()},
                }
                for i, pd in enumerate(per_pdf_dossiers)
            ],
        }

        pdf_struct = _extract_structured_ipo_dossier_from_pdf_text(comp_clean, combined_payload)
        fin_tbl = _sanitize_verified_financial_table(pdf_struct.get("three_year_financial_table") or [])

        if python_extracted_rows:
            py_clean = _sanitize_verified_financial_table(python_extracted_rows)
            if len(py_clean) > len(fin_tbl):
                fin_tbl = py_clean
            else:
                have_p = {re.sub(r"[^a-z0-9]", "", r["period"].lower()) for r in fin_tbl}
                for pr in py_clean:
                    if re.sub(r"[^a-z0-9]", "", pr["period"].lower()) not in have_p:
                        fin_tbl.append(pr)

        if len(fin_tbl) < 2:
            raw_fin_txt = " ".join(
                (pd.get("raw_sections") or {}).get("three_year_financials", "") + " " + (pd.get("raw_sections") or {}).get("balance_sheet_and_debt", "")
                for pd in per_pdf_dossiers
            )
            fb_tbl = _sanitize_verified_financial_table(_extract_3yr_table_from_official_text(raw_fin_txt))
            if len(fb_tbl) > len(fin_tbl):
                fin_tbl = fb_tbl

        if len(fin_tbl) == 0:
            log.error(
                "🛑 Skipped '%s': Uploaded document(s) yielded 0 financial rows (no Revenue/Turnover/PAT/Net Worth found). "
                "Please upload a text-selectable DRHP/RHP, Audited Annual Report, or Form MGT-7.",
                comp_clean,
            )
            continue

        if not comp_site and pdf_struct.get("company_website") and _is_verified_company_domain(pdf_struct["company_website"], comp_clean):
            comp_site = pdf_struct["company_website"]

        seg_val = "SME" if "sme" in str(pdf_struct.get("segment") or item.get("segment") or "").lower() else "Mainboard"
        pb_val = str(pdf_struct.get("price_band") or "To Be Announced").strip() or "To Be Announced"
        open_d = str(pdf_struct.get("open_date") or "TBA").strip() or "TBA"
        close_d = str(pdf_struct.get("close_date") or "TBA").strip() or "TBA"
        reg_val = str(pdf_struct.get("registrar") or combined_meta.get("registrar") or "Check Official RHP").strip()
        lot_val = int(pdf_struct.get("lot_size") or combined_meta.get("lot_size") or 0)
        reg_portal = _match_specific_registrar_portal(reg_val)

        def _join_sec(k):
            return " | ".join((pd.get("raw_sections") or {}).get(k, "") for pd in per_pdf_dossiers if (pd.get("raw_sections") or {}).get(k))[:2600]

        intel_obj = {
            k: v for k, v in {
                "company_history_and_business": pdf_struct.get("company_history_and_business") or _join_sec("business_and_history"),
                "promoters_and_leadership": pdf_struct.get("promoters_and_leadership") or _join_sec("promoters_and_strengths"),
                "strengths": pdf_struct.get("strengths") or _join_sec("promoters_and_strengths"),
                "debt_and_risk_factors": pdf_struct.get("debt_and_risk_factors") or _join_sec("risk_factors"),
                "objects_of_issue": pdf_struct.get("objects_of_issue") or _join_sec("objects_of_issue"),
                "future_plans": pdf_struct.get("future_plans") or _join_sec("future_plans"),
                "three_year_financials": pdf_struct.get("financial_summary_text") or _join_sec("three_year_financials"),
                "balance_sheet_details": _join_sec("balance_sheet_and_debt"),
            }.items() if v
        }

        chosen_obj = {
            "company": comp_clean[:58],
            "symbol": "",
            "segment": seg_val,
            "stage": f"{seg_val} IPO Review",
            "price_band": pb_val,
            "issue_size": _format_ipo_issue_size(pdf_struct.get("issue_size") or "-", pb_val),
            "open_date": open_d,
            "close_date": close_d,
            "dates": f"{open_d} to {close_d}" if open_d.upper() not in ("TBA", "-") else "Upcoming (Dates TBA)",
            "lot_size": lot_val,
            "registrar": reg_val,
            "rhp_url": pdf_urls[0] if pdf_urls else "",
            "company_website": comp_site,
            "company_website_financial_profile": {"website": comp_site} if comp_site else {},
            "annual_report_and_balance_sheet_intel": intel_obj,
            "three_year_financial_table": fin_tbl,
            "direct_registrar_portal": {"name": reg_portal[0], "url": reg_portal[1]} if reg_portal else None,
            "review_slug": review_slug,
            "status": "Open / Upcoming",
            "source_origin": "Official Offer Document / Annual Report PDF",
            "from_manual_pdf_queue": True,
        }

        c_clean_title = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", comp_clean, flags=re.I).strip() or comp_clean
        desk_title = f"{c_clean_title} IPO Review: Business, 3-Year Results, Strengths, Risks & Outlook"
        log.info(
            "📥 Manual IPO Review Ready: %s | Slug=%s | Site=%s | Docs=%d | 3Y Table=%d rows",
            comp_clean, review_slug, comp_site or "None", sources_loaded, len(fin_tbl),
        )
        contexts.append({
            "desk": desk_title,
            "date": ist_now.strftime("%d %b %Y"),
            "focus_mode": "FULL_7POINT_IPO_REVIEW",
            "custom_slug_prefix": review_slug,
            "exact_seo_slug": review_slug,
            "focused_ipos": [chosen_obj],
            "from_manual_pdf_queue": True,
            "force_republish": bool(item.get("force") or is_incomplete_live),
            "editorial_note": "Strictly use verified facts and numbers from the uploaded official PDF / link. Never invent figures or publish buy/sell calls.",
        })
        if limit_n is not None and len(contexts) >= limit_n:
            break

    return contexts


def collect_upcoming_ipo_review_batch(max_items=None):
    """
    STRICTLY MANUAL IPO QUEUE ONLY:
    Never searches or auto-discovers any IPO on its own. Processes ONLY user-uploaded PDFs / links.
    """
    manual_ctxs = collect_manual_uploaded_ipo_contexts(max_items=max_items)
    if not manual_ctxs:
        log.info("ℹ️ No pending user-uploaded IPO PDF or link found in %s / %s — skipping cleanly (0 API calls).", IPO_QUEUE_FILE, IPO_PDF_DIR)
        return []
    log.info("🎯 Processing %d user-uploaded IPO review(s) strictly from %s.", len(manual_ctxs), IPO_QUEUE_FILE)
    return manual_ctxs

# ==========================================
# 4B. OFFICIAL RBI & BANK WEBSITES COLLECTOR (STRICTLY TODAY'S DATE ONLY!)
# ==========================================
OFFICIAL_BANKING_DOMAINS = (
    "rbi.org.in", "pib.gov.in", "sebi.gov.in", "npci.org.in",
    "nseindia.com", "nsearchives.nseindia.com", "bseindia.com",
    "sbi.co.in", "sbicard.com", "hdfcbank.com", "icicibank.com",
    "bankofbaroda.in", "pnbindia.in", "unionbankofindia.co.in",
    "indianbank.in", "idfcfirstbank.com", "centralbankofindia.co.in",
    "axisbank.com", "kotak.com", "bggb.in", "sgbrrb.org",
    "canarabank.com", "bankofindia.co.in", "iob.in", "ucobank.com",
    "bankofmaharashtra.in", "punjabandsindbank.co.in", "indusind.com",
    "yesbank.in", "federalbank.co.in", "rblbank.com", "bandhanbank.com",
    "idbibank.in", "aubank.in", "ujjivansfb.in", "equitasbank.com",
    "suryodaybank.com", "southindianbank.com", "karnatakabank.com",
    "kvb.co.in", "cityunionbank.com", "jkbank.com", "tmb.in",
    "dcbbank.com", "csb.co.in",
)

OFFICIAL_BANK_ANNOUNCEMENT_PAGES = [
    ("RBI (Reserve Bank of India)", "https://rbi.org.in/Scripts/BS_PressReleaseDisplay.aspx"),
    ("RBI (Reserve Bank of India)", "https://rbi.org.in/Scripts/NotificationUser.aspx"),
    ("NPCI (UPI & RuPay)", "https://www.npci.org.in/media/press-releases"),
    ("NPCI (UPI & RuPay)", "https://www.npci.org.in/what-we-do/upi/circulars"),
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
    return bool(host) and any(host == dom or host.endswith("." + dom) for dom in OFFICIAL_BANKING_DOMAINS)


def _parse_date_only(pub_str):
    """Parses a wide variety of Indian official RSS / HTML date formats into a `datetime.date` or None."""
    s = " ".join(str(pub_str or "").replace(",", " ").split()).strip()
    if not s:
        return None
    s_clean = re.sub(r"\s+(?:IST|GMT|UTC|[+-]\d{4})$", "", s, flags=re.I).strip()
    for fmt in (
        "%a %d %b %Y %H:%M:%S",
        "%d %b %Y %H:%M:%S",
        "%d-%b-%Y %H:%M:%S",
        "%d-%b-%Y",
        "%d %b %Y",
        "%d %B %Y",
        "%b %d %Y",
        "%B %d %Y",
        "%Y-%m-%dT%H:%M:%S",
        "%Y-%m-%d %H:%M:%S",
        "%Y-%m-%d",
        "%d/%m/%Y",
        "%d-%m-%Y",
        "%d.%m.%Y",
    ):
        try:
            return datetime.strptime(s_clean[:26].strip(), fmt).date()
        except Exception:
            continue

    m1 = re.search(r"\b(\d{1,2})[\s\-/\.]+(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/\.]+(20\d{2})\b", s, flags=re.I)
    if m1:
        try:
            return datetime.strptime(f"{m1.group(1)} {m1.group(2)[:3]} {m1.group(3)}", "%d %b %Y").date()
        except Exception:
            pass
    m2 = re.search(r"\b(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/\.]+(\d{1,2})[\s\-/\.]+(20\d{2})\b", s, flags=re.I)
    if m2:
        try:
            return datetime.strptime(f"{m2.group(2)} {m2.group(1)[:3]} {m2.group(3)}", "%d %b %Y").date()
        except Exception:
            pass
    m3 = re.search(r"\b(\d{1,2})[/\-.](\d{1,2})[/\-.](20\d{2})\b", s)
    if m3:
        try:
            return datetime(int(m3.group(3)), int(m3.group(2)), int(m3.group(1))).date()
        except Exception:
            pass
    m4 = re.search(r"\b(20\d{2})[/\-.](\d{1,2})[/\-.](\d{1,2})\b", s)
    if m4:
        try:
            return datetime(int(m4.group(1)), int(m4.group(2)), int(m4.group(3))).date()
        except Exception:
            pass
    return None


def _is_today_ist_date(pub_str, today_date=None):
    """
    STRICT TODAY-ONLY DATE GUARD:
    Returns True ONLY when `pub_str` contains an explicit, parseable date equal to TODAY's IST date.
    Empty/missing dates or yesterday/older dates ALWAYS return False — zero stale news ever!
    """
    parsed_d = _parse_date_only(pub_str)
    if parsed_d is None:
        return False
    td = today_date or get_ist_now().date()
    return parsed_d == td


def _detect_banks_in_text(text):
    hits = []
    best_tier = 3
    for disp_name, tier, pat in TRACKED_BANKS:
        if re.search(pat, text, flags=re.I):
            hits.append(disp_name)
            best_tier = min(best_tier, tier)
    return hits, best_tier


def _score_and_classify_banking_item(title, summary, source_tag, link, pub_date_str="", forced_bank="", pdf_excerpt="", today_date=None):
    """
    STRICT OFFICIAL + TODAY-ONLY BANKING SCORER:
      1) Whitelisted Official RBI / PIB / Bank / Exchange domain ONLY.
      2) Explicit TODAY's IST Date ONLY (ZERO yesterday or old updates!).
      3) Already-seen SQLite dedup guard + hard junk compliance filter.
    """
    t_clean = " ".join(str(title or "").split()).strip()
    s_clean = " ".join(str(summary or "").split()).strip()
    if len(t_clean) < 18:
        return None
    if link and not _is_official_banking_url(link):
        return None
    if not _is_today_ist_date(pub_date_str, today_date=today_date):
        return None
    if is_banking_item_seen(t_clean, link):
        return None

    blob = f"{t_clean} {s_clean} {pdf_excerpt[:500]}"
    if BANKING_JUNK_RE.search(blob):
        return None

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

    score = best_weight + 15 + (8 if matched_topics >= 2 else 0) + (15 if best_tier == 1 else (8 if best_tier == 2 else 0))
    if score < 35:
        return None

    short_detail = s_clean if (s_clean and s_clean.lower() not in t_clean.lower()) else ""
    if not short_detail and pdf_excerpt:
        short_detail = pdf_excerpt[:220]
    if len(short_detail) > 230:
        short_detail = short_detail[:227].rsplit(" ", 1)[0] + "..."

    item_out = {
        "bank": banks[0],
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


DATE_EXTRACT_RE = re.compile(
    r"\b(?:\d{1,2}[\s\-/\.]+(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/\.]+20\d{2}|"
    r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]*[\s\-/\.]+\d{1,2},?[\s\-/\.]+20\d{2}|"
    r"\d{1,2}[/\-.]\d{1,2}[/\-.]20\d{2}|20\d{2}[/\-.]\d{1,2}[/\-.]\d{1,2})\b",
    flags=re.I,
)


def _scrape_official_bank_press_page(bank_name, page_url, today_date, limit=6):
    """
    Directly reads an official Indian bank's / RBI's own press-release page (first-party domain ONLY)
    and extracts ONLY announcements whose printed date matches TODAY's IST date!
    """
    resp = http_get(page_url, timeout=8)
    if not resp or not getattr(resp, "text", None):
        return []
    html_txt = resp.text
    out = []
    seen_t = set()
    for m in re.finditer(r'<a\b[^>]*href=["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', html_txt, flags=re.I | re.S):
        href = html.unescape(m.group(1)).strip()
        label = " ".join(html.unescape(strip_html(m.group(2))).split()).strip()
        if len(label) < 24 or len(label) > 210:
            continue
        if re.search(r"\b(cookie|privacy policy|terms and conditions|skip to|click here to|login|netbanking|apply online|careers|locate us|sitemap|feedback|copyright)\b", label, flags=re.I):
            continue
        full_url = urllib.parse.urljoin(page_url, href)
        if not _is_official_banking_url(full_url):
            continue

        # Look for an explicit date inside the link text OR its immediate surrounding HTML context (±280 chars)
        ctx_win = strip_html(html_txt[max(0, m.start() - 280): min(len(html_txt), m.end() + 280)])
        date_hit = ""
        for dm in DATE_EXTRACT_RE.finditer(f"{label} {ctx_win}"):
            if _is_today_ist_date(dm.group(0), today_date=today_date):
                date_hit = dm.group(0).strip()
                break
        if not date_hit:
            continue  # Strictly ignore undated or older announcements!

        tk = re.sub(r"[^a-z0-9]", "", label.lower())[:40]
        if tk in seen_t:
            continue
        seen_t.add(tk)
        out.append({
            "title": label,
            "description": "",
            "link": full_url,
            "pub_date": date_hit,
        })
        if len(out) >= limit:
            break
    return out


def collect_banking_rbi_data():
    """
    Collects ONLY 100% OFFICIAL First-Party Banking & RBI announcements published TODAY (IST):
      1. Official RBI RSS Feeds (rbi.org.in: Press Releases, Notifications, Speeches)
      2. Official PIB Ministry of Finance RSS (pib.gov.in)
      3. Official BSE Bank Announcements JSON API (TODAY ONLY) + Official NSE/BSE RSS Bank Filings
      4. Direct First-Party Official RBI, NPCI & Indian Bank Websites (TODAY's date explicitly verified)
    ZERO old/yesterday news, ZERO third-party media, ZERO stock/forex/gold indices, ZERO paid search!
    """
    ist = get_ist_now()
    today_d = ist.date()
    today_ymd = ist.strftime("%Y%m%d")
    candidates = []

    # 1. Official RBI RSS Feeds (TODAY ONLY)
    for tag, url in [
        ("RBI Press Release", OFFICIAL_FEEDS["rbi_press"]),
        ("RBI Notification", OFFICIAL_FEEDS["rbi_notifications"]),
        ("RBI Official Speech", OFFICIAL_FEEDS["rbi_speeches"]),
    ]:
        for it in fetch_rss_items(url, tag, limit=25):
            scored = _score_and_classify_banking_item(
                it.get("title", ""), it.get("description", ""), tag, it.get("link", ""), it.get("pub_date", ""), today_date=today_d
            )
            if scored:
                candidates.append(scored)

    # 2. Official PIB Ministry of Finance RSS (TODAY ONLY)
    for it in fetch_rss_items(OFFICIAL_FEEDS["pib_finance"], "PIB Govt of India", limit=35):
        scored = _score_and_classify_banking_item(
            it.get("title", ""), it.get("description", ""), "PIB Govt of India", it.get("link", ""), it.get("pub_date", ""), today_date=today_d
        )
        if scored:
            candidates.append(scored)

    # 3A. Official BSE Bank Announcements JSON API — STRICTLY TODAY ONLY (strPrevDate=today_ymd&strToDate=today_ymd)
    bse_bank_api = (
        f"https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w"
        f"?pageno=1&strCat=-1&strPrevDate={today_ymd}&strScrip=&strSearch=P&strToDate={today_ymd}&strType=C&subcategory=-1"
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
                pre_check = _score_and_classify_banking_item(full_title, "", "BSE Official Bank Filing", pdf_link, dt_s, today_date=today_d)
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

    # 3B. Official NSE & BSE RSS Corporate Filings (TODAY ONLY)
    for tag, url in [
        ("NSE Official Bank Filing", OFFICIAL_FEEDS["nse_announcements"]),
        ("BSE Official Bank Filing", OFFICIAL_FEEDS["bse_announcements"]),
        ("BSE Official Notice", OFFICIAL_FEEDS["bse_notices"]),
    ]:
        for it in fetch_rss_items(url, tag, limit=60):
            scored = _score_and_classify_banking_item(
                it.get("title", ""), it.get("description", ""), tag, it.get("link", ""), it.get("pub_date", ""), today_date=today_d
            )
            if scored:
                candidates.append(scored)

    # 4. Direct Official RBI, NPCI & Indian Bank Website Press Releases (STRICTLY TODAY'S DATE ONLY!)
    def _fetch_one_bank_page(pair):
        b_disp, b_url = pair
        found = []
        try:
            for it in _scrape_official_bank_press_page(b_disp, b_url, today_date=today_d, limit=6):
                found.append((b_disp, it))
        except Exception:
            pass
        return found

    with ThreadPoolExecutor(max_workers=8) as pool:
        futs = [pool.submit(_fetch_one_bank_page, pair) for pair in OFFICIAL_BANK_ANNOUNCEMENT_PAGES]
        for fut in as_completed(futs):
            for bank_disp, it in (fut.result() or []):
                scored = _score_and_classify_banking_item(
                    it.get("title", ""), it.get("description", ""), f"{bank_disp} Official Website",
                    it.get("link", ""), it.get("pub_date", ""), forced_bank=bank_disp, today_date=today_d
                )
                if scored:
                    candidates.append(scored)

    # 5. Deduplicate & select top verified TODAY-ONLY official banking updates
    candidates.sort(key=lambda x: x["score"], reverse=True)
    selected = []
    for cand in candidates:
        norm_new = " ".join(re.findall(r"[a-z0-9]+", cand["title"].lower()))
        if any(difflib.SequenceMatcher(None, norm_new, " ".join(re.findall(r"[a-z0-9]+", kept["title"].lower()))).ratio() >= 0.56 for kept in selected):
            continue
        selected.append(cand)
        if len(selected) >= 10:
            break

    rbi_and_govt = [x for x in selected if x["bucket"] == "rbi_and_govt"][:5]
    rates_loans_cards = [x for x in selected if x["bucket"] == "rates_loans_cards"][:5]
    governance_and_major = [x for x in selected if x["bucket"] == "governance_and_major"][:5]

    banks_in_focus = []
    for item in selected:
        for b in item.get("all_banks") or [item["bank"]]:
            if b not in banks_in_focus:
                banks_in_focus.append(b)
    dominant_category = selected[0]["category"] if selected else "RBI & Indian Banking Updates"

    log.info(
        "🏦 Official Banking & RBI Desk [TODAY %s ONLY]: %d verified updates (RBI/Govt: %d | Rates/Loans/Cards: %d | Governance/Major: %d)",
        ist.strftime("%d %b %Y"), len(selected), len(rbi_and_govt), len(rates_loans_cards), len(governance_and_major),
    )
    return {
        "desk": "RBI Official Notices, Bank Interest Rates, Credit Cards & Today's Bank Announcements",
        "date": ist.strftime("%d %b %Y"),
        "snapshot_time_ist": ist.strftime("%I:%M %p IST"),
        "dominant_topic": dominant_category,
        "banks_in_focus": banks_in_focus[:8],
        "rbi_and_govt_updates": rbi_and_govt,
        "rates_loans_and_cards": rates_loans_cards,
        "bank_announcements_and_governance": governance_and_major,
        "total_verified_updates": len(selected),
        "official_bank_portals": [{"name": n, "url": u} for n, u in OFFICIAL_BANK_PORTALS],
    }

DYNAMIC_THUMB_THEMES = {
    "upcoming_ipo_review": [
        ("ipo_prospectus_analysis", "Financial Report Prospectus Analysis Calculator Desk", "IPO Review"),
        ("corporate_tower_listing", "Modern Corporate Glass Skyscraper Business District", "IPO Deep-Dive"),
        ("financial_growth_laptop", "Financial Statement Chart Laptop Office Analytics", "3-Year Financials"),
        ("stock_exchange_bell", "Stock Market Exchange Hall Financial Architecture", "IPO Analysis"),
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
    pool = DYNAMIC_THUMB_THEMES.get(pool_key) or DYNAMIC_THUMB_THEMES["upcoming_ipo_review"]
    recent_keys = set(get_recent_thumb_themes(mode, limit=min(4, max(1, len(pool) - 1))))
    fresh_pool = [item for item in pool if item[0] not in recent_keys] or pool
    idx = int(hashlib.md5(seed_str.encode("utf-8")).hexdigest()[:6], 16) % len(fresh_pool)
    chosen = fresh_pool[idx]
    record_thumb_theme(mode, chosen[0])
    return chosen


def build_banking_thumbnail_meta(ctx, en_pack, today_key=""):
    top_banks = [b.split("(")[0].strip() for b in (ctx.get("banks_in_focus") or [])][:3]
    dom = str(ctx.get("dominant_topic") or "").lower()
    if "credit card" in dom or "offer" in dom:
        pool_key, default_badge = "banking_rbi_cards", "CREDIT CARDS & BANKING"
        default_comp = " & ".join(top_banks[:2]) if top_banks else "Bank Credit Cards"
    elif "home loan" in dom or "interest" in dom or "mclr" in dom:
        pool_key, default_badge = "banking_rbi_loans", "LOANS & INTEREST RATES"
        default_comp = " & ".join(top_banks[:2]) if top_banks else "Home Loan & FD Rates"
    elif "repo" in dom or "rbi" in dom or "govt" in dom:
        pool_key, default_badge = "banking_rbi_rbi", "RBI & BANKING UPDATES"
        default_comp = "RBI & Indian Banks"
    else:
        pool_key, default_badge = "banking_rbi_major", "BANKING UPDATES"
        default_comp = " & ".join(top_banks[:2]) if top_banks else "Indian Banking Updates"
    t_key, photo_q, _ = _pick_non_repeating_thumb_theme("banking_rbi", pool_key, f"banking_rbi|{today_key}|{dom}")
    badge = str((en_pack or {}).get("thumb_badge") or default_badge).strip()[:28]
    sub_hl = str((en_pack or {}).get("thumb_headline") or ctx.get("dominant_topic") or "RBI & BANKING UPDATES").strip()
    return default_comp[:28], photo_q, badge, sub_hl, t_key


def _short_title_hook_for_thumb(raw_hook, seo_title, company_clean="", max_words=6):
    cand = " ".join(str(raw_hook or "").split()).strip()
    if not cand or len(cand.split()) > 9:
        t = " ".join(str(seo_title or "").split()).strip()
        for sep in (":", " - ", " — "):
            if sep in t:
                cand = t.split(sep, 1)[1].strip()
                break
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
    en_p = en_pack or {}
    seo_t = str(en_p.get("seo_title") or ctx.get("desk", "")).strip()
    raw_sub = str(en_p.get("thumb_headline") or "").strip()

    if mode == "banking_rbi":
        c_lbl, p_q, bdg, s_hl, tk = build_banking_thumbnail_meta(ctx, en_p, today_key=today_key)
        short_s = _short_title_hook_for_thumb(s_hl, seo_t, max_words=6) or "Latest RBI & Bank Rules"
        b_pills = [str(ctx.get("dominant_topic") or "Official Banking")[:26], ctx.get("date", "")]
        return c_lbl, p_q, bdg, short_s, "RBI / BANKS", tk, [p for p in b_pills if p][:2]

    # upcoming_ipo_review
    ipo_list = ctx.get("focused_ipos") or []
    first_obj = ipo_list[0] if ipo_list else {}
    first_ipo = str(first_obj.get("company") or "").strip()
    first_clean = re.sub(r"\b(limited|ltd|india|private|pvt)\b", "", first_ipo, flags=re.I).strip()
    biz_hint = " ".join([
        first_clean,
        str((first_obj.get("annual_report_and_balance_sheet_intel") or {}).get("company_history_and_business") or "")[:120],
    ]).strip()
    tk, photo_q, _ = _pick_non_repeating_thumb_theme("upcoming_ipo_review", "upcoming_ipo_review", f"ipo|{today_key}|{first_clean}|{seo_t}")
    enriched_q = f"{biz_hint[:140]} {photo_q}".strip() if biz_hint else photo_q

    seg_lbl = f"{str(first_obj.get('segment') or 'MAINBOARD').upper()} IPO"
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

    comp_lbl = f"{first_clean[:24]} IPO Review" if first_clean else "IPO Review"
    short_s = _short_title_hook_for_thumb(raw_sub, seo_t, company_clean=first_clean, max_words=6) or "3-Year Results, Debt & Risks"
    return comp_lbl[:34], enriched_q, "IPO REVIEW", short_s, "IPO ANALYSIS", tk, pills[:3]


UNSAFE_TREND_TERMS = (
    "target", "buy call", "sell call", "prediction", "multibagger", "forecast",
    "jackpot", "sure shot", "tomorrow prediction", "2027 target", "2028 target",
    "2030", "future price", "upper circuit", "tips", "telegram channel",
)

MODE_FINANCE_TREND_MATCH = {
    "upcoming_ipo_review": ("ipo", "drhp", "rhp", "upcoming ipo", "ipo review", "sme ipo", "mainboard ipo"),
    "banking_rbi": ("rbi", "repo rate", "home loan", "credit card", "hdfc bank", "icici bank", "sbi", "bank of baroda", "pnb", "union bank", "idfc first", "axis bank", "kotak", "fd rate", "bank merger", "npa", "loan waiver", "bank holiday", "bank salary"),
}

MODE_SUGGEST_SEEDS = {
    "upcoming_ipo_review": {
        "en": ["upcoming ipo india 2026", "ipo review financials", "drhp rhp analysis"],
        "gu": ["આવનારા IPO 2026", "IPO રિવ્યૂ", "કંપની ફાઇનાન્શિયલ રિઝલ્ટ"],
        "hi": ["अपकमिंग IPO इंडिया 2026", "IPO रिव्यू और फाइनेंशियल", "कंपनी IPO विश्लेषण"],
        "ta": ["வரவிருக்கும் IPO 2026", "புதிய IPO விமர்சனம்"],
        "te": ["రాబోయే IPO 2026", "కొత్త IPO రివ్యూ"],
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
    return (3 <= len(low) <= 85) and not any(u in low for u in UNSAFE_TREND_TERMS)


def _extract_context_entities(mode, ctx):
    entities = []
    if mode == "upcoming_ipo_review":
        for ipo in (ctx.get("focused_ipos") or [])[:2]:
            c = re.sub(r"\b(limited|ltd|india|industries|private|pvt)\b", "", str(ipo.get("company") or ""), flags=re.I).strip()
            if len(c) >= 3:
                entities.append(c)
    elif mode == "banking_rbi":
        for b in (ctx.get("banks_in_focus") or [])[:4]:
            b_clean = b.split("(")[0].strip()
            if len(b_clean) >= 3:
                entities.append(b_clean)
    return list(dict.fromkeys(entities))[:4]


def fetch_google_trends_and_keywords(mode, ctx):
    trends_india = []
    seen_tr = set()
    match_terms = list(MODE_FINANCE_TREND_MATCH.get(mode, ("ipo", "rbi", "bank")))
    ctx_entities = _extract_context_entities(mode, ctx)
    entity_lows = [e.lower() for e in ctx_entities if len(e) >= 3]

    r_tr = http_get("https://trends.google.com/trending/rss?geo=IN", timeout=7)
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
        except Exception:
            pass

    keywords_by_lang = {lc: [] for lc in ALL_SUPPORTED_LANGS}
    mode_seeds = MODE_SUGGEST_SEEDS.get(mode) or MODE_SUGGEST_SEEDS["upcoming_ipo_review"]
    en_seeds = list(mode_seeds.get("en", []))
    for ent in ctx_entities[:2]:
        if mode == "upcoming_ipo_review":
            en_seeds.extend([f"{ent} ipo review", f"{ent} financials"])
        elif mode == "banking_rbi":
            en_seeds.append(f"{ent} latest news today")

    for lc in ACTIVE_LANGS:
        seeds = en_seeds if lc == "en" else list(mode_seeds.get(lc, []))
        seen_k, out_k = set(), []
        for seed in seeds[:4]:
            ac_url = f"https://suggestqueries.google.com/complete/search?client=firefox&gl=in&hl={lc}&q={urllib.parse.quote(seed)}"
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
        if not out_k:
            out_k = [s for s in seeds if _is_safe_keyword(s)][:4]
        keywords_by_lang[lc] = out_k[:8]

    top_seo_keywords = list(dict.fromkeys(trends_india[:4] + keywords_by_lang.get("en", [])[:6]))[:10]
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

FORBIDDEN_PORTAL_MENTIONS_RE = re.compile(
    r"\b(investorgain|chittorgarh|ipowatch|ipoplatform|zerodha|angel\s*one|angelone|"
    r"livemint|moneycontrol|entrackr|inc42|indiantelevision|techcrunch|business\s*standard|"
    r"economic\s*times|financial\s*express|cnbctv18|ndtv\s*profit|mintgenie|tofler|zaubacorp|tracxn)\b",
    flags=re.I,
)


def run_python_gate(pack, lang_code, context_data):
    failures = []
    if pack.get("meta_description") and len(str(pack["meta_description"]).strip()) > 155:
        pack["meta_description"] = clean_meta_description(pack["meta_description"], max_len=152, lang_code=lang_code)
    seo_t = str(pack.get("seo_title") or "").strip()
    meta_d = str(pack.get("meta_description") or "").strip()
    flat = flatten_pack(pack)

    is_full_ipo_review = str((context_data or {}).get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW"
    min_en_words_use = 760 if is_full_ipo_review else MIN_ENGLISH_WORDS
    min_indic_chars_use = 1280 if is_full_ipo_review else 620
    min_highlights_use = 5 if is_full_ipo_review else 4
    min_faqs_use = 4 if is_full_ipo_review else 3

    if lang_code == "en":
        if len(seo_t) < 32 or len(seo_t) > 108:
            failures.append(f"EN seo_title ({len(seo_t)} chars) must be 34-105 chars.")
        if len(meta_d) < 78 or len(meta_d) > 158:
            failures.append(f"EN meta_description ({len(meta_d)} chars) must be 80-155 chars.")
        wc = len(re.findall(r"[A-Za-z0-9]+", flat))
        if wc < min_en_words_use:
            failures.append(f"EN article too short ({wc} words; minimum {min_en_words_use}).")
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
        failures.append(f"[{lang_code}] highlights must have at least {min_highlights_use} fact-rich points.")
    min_secs = 7 if is_full_ipo_review else 3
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
        failures.append(f"[{lang_code}] Robotic/AI/policy phrases found: {banned[:4]}. Rewrite in plain human language.")

    ctx_low = json.dumps(context_data or {}, ensure_ascii=False).lower()
    if FORBIDDEN_PORTAL_MENTIONS_RE.search(flat):
        m_bad = FORBIDDEN_PORTAL_MENTIONS_RE.search(flat).group(0)
        failures.append(f"[{lang_code}] Third-party portal/media '{m_bad}' mentioned — strictly remove it.")
    if is_full_ipo_review:
        f_comp = ((context_data or {}).get("focused_ipos") or [{}])[0].get("company", "")
        for um in re.finditer(r'https?://[^\s"\'<>)]+', flat, flags=re.I):
            if not _is_verified_company_domain(um.group(0), f_comp):
                failures.append(f"[{lang_code}] External non-company link '{um.group(0)[:60]}' found in prose — remove it.")
                break

    # Strict Anti-AI / Anti-Bot Word Guard
    if re.search(r"\b(chatgpt|openai|gemini|llm|bot|automated|automation|algorithm)\b", flat, flags=re.I) and not re.search(r"\b(automated|automation|algorithm|bot)\b", ctx_low):
        failures.append(f"[{lang_code}] AI/bot/automation wording detected — remove completely so article reads 100% human-written.")
    if re.search(r"\bAI\b", flat) and not re.search(r"\bai\b", ctx_low):
        failures.append(f"[{lang_code}] Stray 'AI' word detected outside verified company context — remove it.")

    body_only = " ".join(str(s.get("body") or "") for s in secs) + " " + str(pack.get("lead") or "")
    if body_only.count("—") > 2:
        failures.append(f"[{lang_code}] Too many em-dashes ({body_only.count('—')}). Replace with normal commas or full stops.")

    if lang_code == "en":
        for idx_s, s in enumerate(secs, 1):
            body_s = str(s.get("body") or "").strip()
            paras = [p.strip() for p in re.split(r"\n\s*\n", body_s) if p.strip()]
            if any(len(p.split()) > 100 for p in paras):
                failures.append(f"[en] Section #{idx_s} has a long paragraph (>100 words). Break into 2-3 sentence paragraphs.")
            sents = [x.strip() for x in re.split(r"(?<=[.!?])\s+", body_s) if len(x.strip().split()) >= 4]
            openers = [" ".join(x.lower().split()[:2]) for x in sents]
            for k_op in range(len(openers) - 2):
                if openers[k_op] == openers[k_op + 1] == openers[k_op + 2]:
                    failures.append(f"[en] Section #{idx_s} repeats '{openers[k_op]}' 3 times in a row — vary sentence starts.")
                    break

    has_3y_tbl_ctx = bool((((context_data or {}).get("focused_ipos") or [{}])[0]).get("three_year_financial_table"))
    if is_full_ipo_review and has_3y_tbl_ctx and len(secs) >= 5:
        sec5_nums = re.findall(r"\d+(?:,\d+)*(?:\.\d+)?", str(secs[4].get("body") or ""))
        non_year_nums = [n for n in sec5_nums if n.replace(",", "") not in {"1", "2", "3", "2022", "2023", "2024", "2025", "2026", "2027"}]
        if len(non_year_nums) < 3:
            failures.append(f"[{lang_code}] Section #5 (3-Year Financial Results) has too few real figures ({len(non_year_nums)}). Cite exact verified figures from `three_year_financial_table`.")

    failures.extend(verify_numbers_against_context(pack, context_data, lang_code))
    return (100 if not failures else max(0, 100 - len(failures) * 15)), failures


def draft_and_verify_language(lang_code, mode, context_data, fmt_cfg, trends_bundle=None):
    lname = LANG_UI[lang_code]["name"]
    voice_rule = fmt_cfg.get(f"{lang_code}_voice") or fmt_cfg["en_voice"]
    today_str = context_data.get("date") or get_ist_now().strftime("%d %b %Y")
    tb = trends_bundle or {}
    live_trends = tb.get("google_trends_india") or []
    lang_kws = (tb.get("keywords_by_lang") or {}).get(lang_code) or tb.get("top_seo_keywords") or []
    trends_str = ", ".join(live_trends[:5]) if live_trends else "Lead with the sharpest verified fact in today's official data."
    kws_str = ", ".join(lang_kws[:7]) if lang_kws else context_data.get("desk", "Indian Finance")

    native_script_samples = {
        "gu": ("ગુજરાતી લિપિ (Gujarati Unicode)", "કંપની IPO રિવ્યૂ: ધંધો, 3 વર્ષના રિઝલ્ટ અને જોખમ | RBI અને બેન્કના આજના મોટા નિર્ણયો"),
        "hi": ("देवनागरी लिपि (Hindi Unicode)", "कंपनी IPO रिव्यू: बिजनेस, 3 साल के नतीजे और जोखिम | RBI और बैंकों के आज के अहम फैसले"),
        "ta": ("தமிழ் எழுத்து (Tamil Unicode)", "IPO விமர்சனம்: வணிகம், 3 ஆண்டு முடிவுகள் & அபாயங்கள் | RBI மற்றும் வங்கி முக்கிய அறிவிப்புகள்"),
        "te": ("తెలుగు లిపి (Telugu Unicode)", "IPO రివ్యూ: వ్యాపారం, 3 సంవత్సరాల ఫలితాలు & రిస్కులు | RBI మరియు బ్యాంకుల నేటి ముఖ్య ప్రకటనలు"),
    }
    ns_label, ns_example = native_script_samples.get(lang_code, (lname, ""))
    is_deep_review = (str((context_data or {}).get("focus_mode") or "") == "FULL_7POINT_IPO_REVIEW")

    lang_script_rule = (
        ("Write an original, deeply researched Indian English editorial piece (1,050-1,350 words across lead, 5-6 highlights, 7 sections, and 5 FAQs)." if is_deep_review else "Write in clear, natural Indian English journalism (420-580 words across lead, highlights, 3 sections, and 3-4 FAQs).")
        if lang_code == "en" else
        f"MANDATORY NATIVE SCRIPT RULE ({ns_label}): Write EVERY SINGLE JSON VALUE (`seo_title`, `meta_description`, `lead`, `highlights`, `sections[].heading`, `sections[].body`, `faqs[].q`, `faqs[].a`, `seo_keywords`) in 100% pure, fluent {ns_label} — NEVER English prose or Romanized text! Example tone: '{ns_example}'. Keep only digits (0-9), company/bank names, and standard abbreviations (RBI, IPO, SEBI, UPI, FD, EMI, PAT, FY26) in English."
    )
    extra_en_keys = (
        ',\n  "thumb_headline": "Short 3-6 word punchy English hook matching seo_title (do NOT repeat company/bank name)",\n  "thumb_badge": "2-word uppercase badge e.g. IPO REVIEW or RBI & BANKING"'
        if lang_code == "en" else ""
    )
    extra_gu_key = (
        ',\n  "telegram_note": "2 crisp neutral Gujarati sentences summarizing the main takeaway for readers"'
        if lang_code == "gu" else ""
    )

    if is_deep_review:
        sections_json_spec = (
            '  "sections": [\n'
            f'    {{"heading": "Natural unnumbered heading about Company Business, Promoters & Operations in {lname}", "body": "140-185 words across 3 crisp human paragraphs (use \\n\\n): business model, history, promoters, products & operations"}},\n'
            f'    {{"heading": "Natural unnumbered heading about Key Strengths (What Works in Favour) in {lname}", "body": "130-170 words across 2-3 crisp paragraphs (use \\n\\n): verified business strengths backed by numbers"}},\n'
            f'    {{"heading": "Natural unnumbered heading about Key Risks, Debt & Concerns in {lname}", "body": "130-170 words across 2-3 crisp paragraphs (use \\n\\n): debt/losses, concentration, competition or margin pressures"}},\n'
            f'    {{"heading": "Natural unnumbered heading about Why the Company Is Launching an IPO in {lname}", "body": "115-150 words across 2-3 crisp paragraphs (use \\n\\n): Fresh Issue vs OFS and exact verified objects of issue"}},\n'
            f'    {{"heading": "Natural unnumbered heading about Last 3 Years Financial Results & Balance Sheet in {lname}", "body": "155-200 words across 3 crisp paragraphs (use \\n\\n): exact Total Income, Revenue, Profit/Loss (PAT), Assets, Net Worth & Borrowings"}},\n'
            f'    {{"heading": "Natural unnumbered heading about Future Plans & Growth Roadmap in {lname}", "body": "115-150 words across 2-3 crisp paragraphs (use \\n\\n): expansion plans and stated growth roadmap"}},\n'
            f'    {{"heading": "Natural unnumbered heading for Final Outlook / નિષ્કર્ષ / निष्कर्ष in {lname}", "body": "120-155 words across 2-3 crisp paragraphs (use \\n\\n): candid balanced wrap-up with zero buy/sell tips"}}\n'
            '  ],\n'
        )
        desk_instruction = (
            "Write a thorough, 100% human-written 7-section IPO review strictly on `focused_ipos[0]` using ONLY verified facts from the uploaded official document(s) in `annual_report_and_balance_sheet_intel` and `three_year_financial_table`. "
            "Return EXACTLY 7 sections in order: (1) Business & Promoters, (2) Strengths, (3) Risks & Debt, (4) Objects of Issue / Why IPO, (5) Last 3 Years Financial Results & Balance Sheet (cite exact verified figures!), (6) Future Plans, (7) Balanced Editorial Outlook (ZERO Apply/Avoid/Buy tips). "
            "Weave '<Company Name> IPO Review' naturally into `seo_title` and `meta_description`."
        )
    else:
        sections_json_spec = (
            '  "sections": [\n'
            f'    {{"heading": "Natural human heading 1 in {lname}", "body": "135-170 words in crisp 2-3 sentence paragraphs (use \\n\\n)"}},\n'
            f'    {{"heading": "Natural human heading 2 in {lname}", "body": "135-170 words in crisp 2-3 sentence paragraphs (use \\n\\n)"}},\n'
            f'    {{"heading": "Natural human heading 3 in {lname}", "body": "125-160 words in crisp 2-3 sentence paragraphs (use \\n\\n)"}}\n'
            '  ],\n'
        )
        desk_instruction = (
            "Write directly for ordinary Indian bank account holders, home-loan borrowers, FD depositors, and credit-card users in warm, clear human language. "
            "Cover ONLY today's verified official stories in `rbi_and_govt_updates`, `rates_loans_and_cards`, and `bank_announcements_and_governance`. "
            "Explain plainly what actually changes for customers today. NEVER invent interest rates, card charges, cashback numbers, or dates not present in the VERIFIED DATA below. "
            "Remind readers to check final terms directly on the official RBI / bank website."
        )

    draft_prompt = f"""
You are Sachin Patel, Founder & Editor of Market Munafa, writing an original 100% HUMAN financial article dated {today_str}.
DESK: {context_data.get('desk')}
EDITORIAL VOICE [{fmt_cfg['name']}]:
{voice_rule}

{STRICT_HUMAN_WRITING_MANDATE}

EDITORIAL & FACTUAL RULES:
1. {lang_script_rule}
2. {desk_instruction}
3. 0% NUMERIC HALLUCINATION: Use ONLY exact verified figures from the OFFICIAL DATA below. Zero markdown (** or ##). Zero AI/bot clichés.
4. NATURAL SEO FOR GOOGLE DISCOVER & GOOGLE NEWS:
   - Search interest cues: {trends_str}
   - Relevant {lname} phrases: {kws_str}
   - Weave 2-3 natural reader phrases cleanly into `seo_title`, `meta_description`, and FAQs without keyword stuffing.

VERIFIED OFFICIAL DATA ({today_str}):
{json.dumps(context_data, ensure_ascii=False)}

Return ONLY valid JSON:
{{
  "seo_title": "Crisp, natural human Google News/Discover headline in {lname} for {today_str}",
  "meta_description": "Complete 110-146 char sentence in {lname} summarizing the key verified facts",
  "lead": "70-95 word compelling, human-written opening lead with the sharpest verified fact upfront",
  "highlights": ["Detailed fact-rich point 1", "Point 2", "Point 3", "Point 4", "Point 5 (mandatory for IPO reviews)"],
{sections_json_spec}  "faqs": [
    {{"q": "Natural reader question 1 in {lname}?", "a": "Clear 2-3 sentence factual answer using ONLY verified numbers."}},
    {{"q": "Natural reader question 2 in {lname}?", "a": "Clear 2-3 sentence factual answer using ONLY verified numbers."}},
    {{"q": "Natural reader question 3 in {lname}?", "a": "Clear 2-3 sentence factual answer using ONLY verified numbers."}},
    {{"q": "Natural reader question 4 in {lname}?", "a": "Clear 2-3 sentence factual answer using ONLY verified numbers."}},
    {{"q": "Natural reader question 5 in {lname} (for IPO reviews)?", "a": "Clear 2-3 sentence factual answer using ONLY verified numbers."}}
  ],
  "seo_keywords": ["5 to 7 clean search phrases in {lname} matching this article"]{extra_en_keys}{extra_gu_key}
}}
"""

    cur = None
    for draft_try in range(3):
        parsed = parse_json_safely(call_ai_json(draft_prompt, temperature=0.45 if draft_try == 0 else 0.35, preferred_model=GEMINI_MODEL))
        if isinstance(parsed, dict) and parsed.get("sections"):
            cur = clean_text_polish(enforce_english_digits(parsed), lang_hint=lang_code)
            break
        time.sleep(1.5)
    if not cur:
        return None

    def _rescue_native_script_if_needed(draft_obj, attempt_idx=1):
        if lang_code == "en" or not isinstance(draft_obj, dict):
            return draft_obj
        rng_chk = SCRIPT_RANGES[lang_code]
        t_chars, _ = script_stats(str(draft_obj.get("seo_title") or ""), rng_chk)
        all_chars, all_ratio = script_stats(flatten_pack(draft_obj), rng_chk)
        if t_chars >= 8 and all_chars >= 300 and all_ratio >= 0.35:
            return draft_obj
        log.warning("🔁 [%s | %s] Rewriting draft into pure %s Unicode script...", mode.upper(), lang_code.upper(), ns_label)
        rescue_prompt = f"""
Rewrite EVERY SINGLE TEXT VALUE in the JSON below into 100% natural, fluent, human-written {ns_label} journalism!
Preserve ALL exact JSON keys, ALL numbers (0-9), ₹ amounts, %, dates, and company/bank names with 100% accuracy.
Keep `meta_description` between 90 and 150 chars in {ns_label}. Zero markdown, zero AI clichés.
Return ONLY the valid JSON object.

DRAFT:
{json.dumps(draft_obj, ensure_ascii=False)}
"""
        rescued = parse_json_safely(call_ai_json(rescue_prompt, temperature=0.25, preferred_model=GEMINI_MODEL))
        if isinstance(rescued, dict) and rescued.get("sections"):
            rescued = clean_text_polish(enforce_english_digits(rescued), lang_hint=lang_code)
            r_chars, _ = script_stats(flatten_pack(rescued), rng_chk)
            if r_chars > all_chars:
                return rescued
        return draft_obj

    cur = _rescue_native_script_if_needed(cur, attempt_idx=1)
    best_candidate, best_total = None, -1
    hard_blocker_kws = (
        "UNVERIFIED FIGURE", "UNVERIFIED AMOUNT", "UNVERIFIED PERCENTAGE",
        "UNVERIFIED SUBSCRIPTION", "UNVERIFIED YEAR", "Cross-script",
        "Arabic/Urdu", "Unsupported foreign script", "Third-party portal",
        "External non-company link", "must be natural in native script",
        "full text too short or leaked into English", "has too few real figures",
        "AI/bot/automation wording", "Stray 'AI' word",
    )

    effective_rounds = max(MAX_AUDIT_ROUNDS, 2)
    for rnd in range(1, effective_rounds + 1):
        py_sc, py_fails = run_python_gate(cur, lang_code, context_data)
        if lang_code != "en" and any("native script" in f or "leaked into English" in f for f in py_fails):
            cur = _rescue_native_script_if_needed(cur, attempt_idx=rnd + 1)
            py_sc, py_fails = run_python_gate(cur, lang_code, context_data)

        alerts = (
            "CRITICAL QUALITY FIXES REQUIRED 100%:\n- " + "\n- ".join(py_fails)
            if py_fails else
            f"Hard checks passed 100/100! Perform a ruthless senior {lname} editor polish so every single line reads genuinely human-written for Google News, Google Discover & AdSense."
        )
        audit_prompt = f"""
You are the Chief Editor of Market Munafa reviewing this {lname} article before publication.
Your #1 goal: every reader — and Google News / Discover / AdSense reviewers — must immediately recognize this as authentic, original human financial journalism.
{alerts}

{STRICT_HUMAN_WRITING_MANDATE}

FINAL EDITORIAL CHECKLIST:
- Rewrite ANY line that sounds mechanical, formulaic, repetitive, or literally translated into crisp, warm, natural {ns_label} journalism.
- Eliminate ALL clichés, em-dash overuse, meta-intros, and any AI/bot words.
- Keep 100% pure {ns_label} script, English digits (0-9), exact verified figures (0% numeric error), zero fake quotes, zero SEBI-unsafe advice, and zero markdown.
- Return `"editor_score": 100` and `"issues_found": []` ONLY when zero errors and zero robotic lines remain.
Return ONLY valid JSON containing ALL original keys PLUS `"editor_score"` (int 0-100) and `"issues_found"` (list).

VERIFIED OFFICIAL DATA: {json.dumps(context_data, ensure_ascii=False)}
CURRENT DRAFT: {json.dumps(cur, ensure_ascii=False)}
"""
        aud = parse_json_safely(call_ai_json(audit_prompt, temperature=0.18 if py_fails else 0.12, preferred_model=GEMINI_MODEL))
        if not isinstance(aud, dict):
            time.sleep(1.5)
            continue
        aud = clean_text_polish(enforce_english_digits(aud), lang_hint=lang_code)
        ed_sc = int(aud.get("editor_score", 0))
        ed_issues = [str(x).strip() for x in (aud.get("issues_found") or []) if str(x).strip()]
        post_py, post_fails = run_python_gate(aud, lang_code, context_data)
        tot_sc = post_py + ed_sc
        log.info(
            "📊 [%s | %s] Round %d/%d -> Gate:%d + Editor:%d = %d/200%s",
            mode.upper(), lang_code.upper(), rnd, effective_rounds, post_py, ed_sc, tot_sc,
            (" | Fixes: " + " ; ".join(post_fails[:3])) if post_fails else "",
        )
        clean_pack = {k: v for k, v in aud.items() if k not in ("editor_score", "issues_found")}
        has_hard_blocker = any(any(hk in f for hk in hard_blocker_kws) for f in post_fails)
        if not has_hard_blocker and tot_sc > best_total:
            best_total = tot_sc
            best_candidate = clean_pack
        if post_py == 100 and not post_fails and (ed_sc >= 92 or not ed_issues):
            return clean_pack
        cur = clean_pack
        time.sleep(1.2)

    if best_candidate is not None and best_total >= 180:
        log.info("✅ [%s | %s] Accepted verified editorial draft (%d/200, zero hard blockers).", mode.upper(), lang_code.upper(), best_total)
        return best_candidate
    return None

# ==========================================
# 6. DATA TABLE & 5-FORMAT HTML BUILDER
# ==========================================
def _parse_financial_cell_value(cell_str):
    """Parses a financial cell like '₹1,025.4 Cr', '-₹128.5 Cr', '(45.2) Cr', or '₹850 Lakh' into (float_val_in_unit, unit_label)."""
    s = str(cell_str or "").strip()
    if not s or s in ("-", "--", "—", "N/A", "NA"):
        return None, ""
    is_neg = ("-" in s) or (s.startswith("(") and s.endswith(")"))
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
    return f"{tbl_html}\n{chart_html}"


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
    if mode == "upcoming_ipo_review":
        for ipo in (ctx.get("focused_ipos") or []):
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

            ov_rows = [
                ("IPO Name & Segment", f"{ipo['company']} ({ipo['segment']})"),
                ("Price Band", ipo.get("price_band") or "-"),
                ("Issue Size", ipo.get("issue_size") or "-"),
                ("Open – Close Dates", ipo.get("dates") or "-"),
                ("Lot Size", f"{ipo['lot_size']} Shares" if ipo.get("lot_size") else "-"),
                ("Official Registrar", ipo.get("registrar") or "-"),
            ]
            if ipo.get("company_website") and _is_verified_company_domain(ipo["company_website"], ipo["company"]):
                ov_rows.append(("Official Company Website", f"__LINK__{ipo['company_website']}"))

            ov_html = ""
            for k_lbl, v_val in ov_rows:
                if isinstance(v_val, str) and v_val.startswith("__LINK__"):
                    u = v_val[len("__LINK__"):]
                    cell = f"<a href='{html.escape(u, quote=True)}' target='_blank' rel='nofollow noopener' style='color:#b91c1c;font-weight:700;text-decoration:none;'>{html.escape(u)} &#8599;</a>"
                else:
                    cell = html.escape(str(v_val))
                ov_html += f"<tr style='border-bottom:1px solid #e2e8f0;'><td style='padding:8px;font-weight:700;width:36%;'>{html.escape(k_lbl)}</td><td style='padding:8px;'>{cell}</td></tr>"
            blocks.append(_table_wrap(f"{ipo['company']} — Key IPO Details ({ctx.get('date')})", ["Parameter", "Official Details"], ov_html))

    elif mode == "banking_rbi":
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
                f"RBI Official Notices & Directives — {ctx.get('date')}",
                ["Authority / Bank", "Category", "Official Update", "Source"],
                _bank_news_rows(ctx["rbi_and_govt_updates"]),
            ))
        if ctx.get("rates_loans_and_cards"):
            blocks.append(_table_wrap(
                f"Loans, FD Interest Rates & Credit Card Updates — {ctx.get('date')}",
                ["Bank", "Category", "Official Announcement", "Source"],
                _bank_news_rows(ctx["rates_loans_and_cards"]),
            ))
        if ctx.get("bank_announcements_and_governance"):
            blocks.append(_table_wrap(
                f"Bank Mergers, Leadership, NPA & Policy Updates — {ctx.get('date')}",
                ["Bank", "Category", "Official Announcement", "Source"],
                _bank_news_rows(ctx["bank_announcements_and_governance"]),
            ))
        blocks.append(_build_official_bank_portals_html(lang_code))

    return "\n".join(blocks)


def _paras_html(text):
    chunks = [p.strip() for p in re.split(r"\n\s*\n", str(text or "").strip()) if p.strip()]
    return "".join(f"<p style='margin-bottom:14px;line-height:1.82;'>{html.escape(c)}</p>" for c in chunks)


def build_article_body_html(lang_code, mode, pack, tables_html, related_posts, fmt_cfg, ist_now, available_langs, trends_bundle=None, inline_fin_visual_html=""):
    ui = LANG_UI[lang_code]
    iso_date = ist_now.isoformat(timespec="seconds")
    disp_time = ist_now.strftime("%B %d, %Y, %I:%M %p IST")
    title = str(pack["seo_title"]).strip()
    meta_desc = clean_meta_description(pack.get("meta_description") or pack.get("lead", ""), max_len=155, lang_code=lang_code)
    uid = hashlib.md5(f"{title}|{iso_date}|{lang_code}".encode("utf-8")).hexdigest()[:8]
    esc_title = html.escape(title, quote=True)
    _, hi_lbl, faq_lbl = fmt_cfg["box_labels"].get(lang_code, fmt_cfg["box_labels"]["en"])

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
            lang_links.append(f'<button type="button" onclick="mmLangNotice_{uid}(\'{code}\')" style="padding:8px 15px;border:1.5px solid #cbd5e1;border-radius:6px;background:#fff;color:#475569;font-weight:700;font-size:14px;cursor:pointer;">{html.escape(lbl)}</button>')

    pending_box = ""
    if pending_codes:
        pm = json.dumps({c: PENDING_LANG_MESSAGES[c] for c in pending_codes}, ensure_ascii=False)
        pending_box = f'<div id="mm-note-{uid}" style="display:none;background:#fffbeb;border:1px solid #f59e0b;border-radius:6px;padding:11px 14px;margin-bottom:16px;font-weight:700;color:#92400e;text-align:center;"></div><script>(function(){{var m={pm};window["mmLangNotice_{uid}"]=function(c){{var b=document.getElementById("mm-note-{uid}");if(b){{b.textContent=m[c]||"";b.style.display="block";}}}};}})();</script>'

    lead_box = f'<p style="font-size:16.5px;line-height:1.85;color:#0f172a;font-weight:500;margin:0 0 18px 0;">{html.escape(str(pack.get("lead", "")))}</p>'
    hi_li = "".join(f"<li style='margin-bottom:8px;line-height:1.7;'>{html.escape(str(x))}</li>" for x in (pack.get("highlights") or []))
    hi_box = f'<div style="background:#ffffff;border:1px solid #e2e8f0;border-left:4px solid #b91c1c;border-radius:6px;padding:15px 18px;margin-bottom:20px;"><h2 style="margin:0 0 10px 0;font-size:18px;">{html.escape(hi_lbl)}</h2><ul style="margin:0;padding-left:20px;">{hi_li}</ul></div>'

    sec_chunks = []
    secs_list = list(pack.get("sections") or [])
    fin_injected = False
    for s_idx, s in enumerate(secs_list):
        h_txt = str(s.get("heading", ""))
        chunk = f'<h2 style="font-size:20px;color:#0f172a;margin:26px 0 10px 0;line-height:1.38;font-weight:800;">{html.escape(h_txt)}</h2>'
        if inline_fin_visual_html and not fin_injected and (
            (len(secs_list) >= 7 and s_idx == 4)
            or re.search(r"balance\s*sheet|financial\s+result|3\s*year|નાણાકીય|બેલેન્સશીટ|વર્ષના|वित्तीय|बैलेंसशीट|நிதி|ఆర్థిక", h_txt, flags=re.I)
        ):
            chunk += f"{inline_fin_visual_html}{_paras_html(s.get('body', ''))}"
            fin_injected = True
        else:
            chunk += _paras_html(s.get("body", ""))
        sec_chunks.append(chunk)
    if inline_fin_visual_html and not fin_injected:
        sec_chunks.append(inline_fin_visual_html)
    sec_html = "".join(sec_chunks)

    faq_cards, faq_schema_items = "", []
    for fq in (pack.get("faqs") or []):
        q = re.sub(r"^(?:Q|પ્ર|प्र|கே|ప్ర)\s*[:：]\s*", "", str(fq.get("q") or "").strip(), flags=re.I)
        a = str(fq.get("a") or "").strip()
        if q and a:
            faq_cards += f'<div style="background:#f8fafc;border:1px solid #e2e8f0;border-radius:6px;padding:13px 15px;margin-bottom:10px;"><h3 style="margin:0 0 6px 0;font-size:15.5px;">{ui["q_prefix"]} {html.escape(q)}</h3><p style="margin:0;font-size:14.5px;line-height:1.7;">{html.escape(a)}</p></div>'
            faq_schema_items.append({"@type": "Question", "name": q, "acceptedAnswer": {"@type": "Answer", "text": a}})
    faq_box = f'<div style="margin:24px 0;"><h2 style="font-size:19px;margin-bottom:12px;border-left:4px solid #b91c1c;padding-left:10px;">{html.escape(faq_lbl)}</h2>{faq_cards}</div>' if faq_cards else ""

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

    article_sec = "IPO Review" if mode == "upcoming_ipo_review" else "Banking & Personal Finance"
    schema_json = json.dumps([
        {
            "@context": "https://schema.org",
            "@type": "NewsArticle",
            "headline": title[:110],
            "description": meta_desc,
            "keywords": ", ".join(merged_kws) if merged_kws else "IPO Review, Indian Banking, RBI Updates, Market Munafa",
            "articleSection": article_sec,
            "inLanguage": ui["in_lang"],
            "isAccessibleForFree": True,
            "mainEntityOfPage": {"@type": "WebPage", "@id": f"__MM_URL_{lang_code.upper()}__"},
            "url": f"__MM_URL_{lang_code.upper()}__",
            "image": [{"@type": "ImageObject", "url": "__MM_THUMB_URL__", "width": 1280, "height": 720, "representativeOfPage": True}, "__MM_THUMB_URL__"],
            "datePublished": iso_date,
            "dateModified": iso_date,
            "author": {"@type": "Person", "name": AUTHOR_NAME, "url": f"{SITE_BASE_URL}/about", "jobTitle": "Founder & Financial Editor"},
            "publisher": {"@type": "Organization", "name": "Market Munafa", "url": SITE_BASE_URL, "logo": {"@type": "ImageObject", "url": SITE_LOGO_URL}},
        },
        {"@context": "https://schema.org", "@type": "FAQPage", "mainEntity": faq_schema_items},
    ], ensure_ascii=False)

    # Clean, semantic, 100% human-editorial HTML (ZERO template/bot attributes in DOM!)
    body_html = f"""
    <script type="application/ld+json">{schema_json}</script>
    <article id="mm-article-{uid}" style="font-family:{ui['font_css']};line-height:1.82;">
      <figure style="margin:0 0 16px 0;text-align:center;">
        <img src="__MM_THUMB_URL__" alt="{esc_title}" width="1280" height="720" loading="eager" fetchpriority="high" style="width:100%;height:auto;border-radius:6px;" />
        <figcaption style="font-size:12.5px;color:#64748b;margin-top:6px;">{html.escape(title)} | Market Munafa</figcaption>
      </figure>
      <div style="font-size:13px;color:#64748b;text-align:center;margin-bottom:14px;">
        {html.escape(ui['byline_lbl'])}: <a href="{SITE_BASE_URL}/about" style="color:#0f172a;font-weight:700;text-decoration:none;">{html.escape(AUTHOR_NAME)}</a>
        &nbsp;|&nbsp; {html.escape(ui['updated_lbl'])}: <time datetime="{iso_date}">{disp_time}</time>
        &nbsp;|&nbsp; {html.escape(ui['source_lbl'])}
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
        f'🌐 <a href="{html.escape(gu_url, quote=True)}"><b>ગુજરાતીમાં પૂરો લેખ વાંચો</b></a> | '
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
# 7. DESK METADATA & MAIN RUNNER (ONLY 2 MANUAL DESKS)
# ==========================================
DESK_META = {
    "upcoming_ipo_review": {
        "slug_prefix": "ipo-review",
        "labels": ["IPO"],
        "thumb_comp": "IPO Review",
        "thumb_badge": "IPO REVIEW",
        "thumb_kw": "Financial Report Prospectus Analysis Stock Exchange India",
    },
    "banking_rbi": {
        "slug_prefix": "rbi-banking-updates-india",
        "labels": ["BANK CREDIT CARDS", "RBI & BANKING"],
        "thumb_comp": "RBI & Indian Banks",
        "thumb_badge": "RBI & BANKING UPDATES",
        "thumb_kw": "Reserve Bank of India SBI HDFC ICICI Banking Finance Mumbai",
    },
}


def run_upcoming_ipo_batch(force_run=False, max_items_override=None):
    batch_ctxs = collect_upcoming_ipo_review_batch(max_items=max_items_override)
    if not batch_ctxs:
        return False
    published_count = 0
    for idx_u, single_ctx in enumerate(batch_ctxs, 1):
        if not GEMINI_LIMITER.can_call(2):
            log.warning("🛑 Daily quota low after %d IPO review(s) — remaining items will continue on next manual run.", published_count)
            break
        slug_pref = single_ctx.get("custom_slug_prefix") or f"ipo-review-{idx_u}"
        log.info("📌 [%d/%d] Processing Manual IPO Review -> %s", idx_u, len(batch_ctxs), single_ctx.get("desk", slug_pref))
        ok = run_desk(
            "upcoming_ipo_review",
            force_run=force_run,
            preloaded_ctx=single_ctx,
            override_desk_key=f"upcoming_ipo|{slug_pref}",
            override_state_key=f"upcoming_ipo_review|{slug_pref}",
        )
        if ok:
            published_count += 1
    log.info("✅ Manual IPO Batch finished: %d/%d item(s) processed.", published_count, len(batch_ctxs))
    return published_count > 0


def run_desk(mode, force_run=False, preloaded_ctx=None, override_desk_key=None, override_state_key=None):
    init_db()
    if mode not in ("upcoming_ipo_review", "banking_rbi"):
        raise ValueError(f"Unsupported mode: {mode}. Only 'upcoming_ipo_review' and 'banking_rbi' are enabled.")

    if mode == "upcoming_ipo_review" and preloaded_ctx is None:
        return run_upcoming_ipo_batch(force_run=force_run)

    ist_now = get_ist_now()
    today_key = ist_now.strftime("%Y-%m-%d")
    desk_key = override_desk_key or f"{today_key}|{mode}"
    state_slot = override_state_key or mode

    if is_desk_complete_in_db(desk_key) and not force_run:
        log.info("✅ Desk '%s' (%s) is already published in all %d languages — skipping.", mode, desk_key, len(ACTIVE_LANGS))
        return False

    if not GEMINI_LIMITER.can_call(2):
        log.warning("🛑 Daily quota too low (%d left).", GEMINI_LIMITER.remaining_today())
        return False

    state = load_pulse_state(today_key)
    desk_state = dict((state.get("desks") or {}).get(state_slot) or {})
    published_packs = dict(desk_state.get("published_packs") or {})
    published_times = dict(desk_state.get("published_times") or {})
    already_done = [lc for lc in ACTIVE_LANGS if lc in published_packs]
    pending = [lc for lc in ACTIVE_LANGS if lc not in already_done]
    if not pending:
        return False

    log.info("🚀 Running [%s] | Done: %s | Pending: %s", mode.upper(), already_done or "None", pending)
    recent_posts = fetch_existing_posts(limit=250)

    if mode == "upcoming_ipo_review":
        ctx = preloaded_ctx
        if not ctx or not ctx.get("focused_ipos"):
            log.info("ℹ️ No manual uploaded IPO ready — skipping (0 API calls).")
            return False
        live_reg_check = _build_published_ipo_registry(existing_posts=recent_posts)
        f0 = ctx["focused_ipos"][0]
        target_sl_chk = str(ctx.get("exact_seo_slug") or f0.get("review_slug", "")).strip().lower()
        dup_live, dup_why = _is_ipo_already_published(f0.get("company", ""), target_sl_chk, live_reg_check)
        live_sl_langs = set((live_reg_check.get("slug_langs") or {}).get(target_sl_chk) or set())
        incomplete_on_site = bool(dup_live and live_sl_langs and len(live_sl_langs) < len(ACTIVE_LANGS))
        if dup_live and not force_run and not ctx.get("force_republish") and not incomplete_on_site and not published_packs:
            log.info("⏭️ Duplicate guard skipped '%s' (%s) — 0 API calls!", f0.get("company", ""), dup_why)
            return False
    else:
        ctx = collect_banking_rbi_data()
        if not ctx.get("total_verified_updates"):
            log.info("ℹ️ આજની તારીખના (%s) કોઈ નવા સત્તાવાર RBI કે બેન્ક સમાચાર નથી — સ્કિપ કર્યું (0 API calls).", ist_now.strftime("%d %b %Y"))
            return False

    saved_style = str(desk_state.get("writing_style") or "").strip()
    fmt_cfg = next((f for f in HUMAN_FORMATS if f["id"] == saved_style), None) or select_human_format(today_key, state_slot, recent_posts)
    desk_state["writing_style"] = fmt_cfg["id"]
    log.info("🎨 Editorial Voice Selected: %s", fmt_cfg["name"])

    trends_bundle = desk_state.get("trends_bundle") or fetch_google_trends_and_keywords(mode, ctx)
    desk_state["trends_bundle"] = trends_bundle

    meta = DESK_META[mode]
    slug_prefix_use = (ctx.get("custom_slug_prefix") or meta["slug_prefix"]).strip("-")
    custom_slug = ctx.get("exact_seo_slug") or desk_state.get("slug") or f"{slug_prefix_use}-{today_key}"
    tables_by_lang = {c_lc: build_desk_tables_html(mode, ctx, lang_code=c_lc) for c_lc in ACTIVE_LANGS}
    fin_visual_by_lang = {}
    if mode == "upcoming_ipo_review":
        f_ipos = ctx.get("focused_ipos") or []
        if f_ipos and f_ipos[0].get("three_year_financial_table"):
            fin_visual_by_lang = {
                c_lc: _build_3yr_financial_table_and_chart_html(f_ipos[0]["company"], f_ipos[0]["three_year_financial_table"], lang_code=c_lc)
                for c_lc in ACTIVE_LANGS
            }

    newly_drafted = []
    for lc in pending:
        if lc != "en" and "en" not in published_packs:
            log.warning("⚠️ Waiting for EN primary page before drafting [%s].", lc.upper())
            break
        if not GEMINI_LIMITER.can_call(2):
            log.warning("🛑 Daily quota low (%d left) — remaining languages will finish on next run.", GEMINI_LIMITER.remaining_today())
            break
        try:
            pack = draft_and_verify_language(lc, mode, ctx, fmt_cfg, trends_bundle=trends_bundle)
        except DailyGeminiQuotaExhausted as q_exc:
            log.error("🛑 %s", q_exc)
            break
        except Exception as exc:
            log.warning("⚠️ [%s] Editorial draft warning: %s", lc.upper(), exc)
            continue
        if not pack:
            log.warning("⚠️ [%s] Did not pass 200/200 editorial check — continuing.", lc.upper())
            continue
        published_packs[lc] = pack
        published_times[lc] = get_ist_now().isoformat(timespec="seconds")
        newly_drafted.append(lc)

    if not newly_drafted or "en" not in published_packs:
        return False

    ready_langs = [c for c in ACTIVE_LANGS if c in published_packs]
    existing_thumb = str(desk_state.get("thumb_url") or "").strip()
    local_thumb_path = None
    if not existing_thumb:
        t_comp, t_kw, t_badge, t_sub, t_exch, t_theme_key, t_pills = build_dynamic_thumbnail_meta(mode, ctx, published_packs["en"], today_key)
        local_thumb_path = create_editorial_news_thumbnail(
            company_name=t_comp,
            headline=t_kw,
            badge_text=t_badge,
            sub_info=t_sub,
            slug_id=f"{custom_slug[:34]}_{t_theme_key[:10]}",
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
            c, mode, published_packs[c], tables_by_lang.get(c, ""), recent_posts, fmt_cfg, p_dt, ready_langs,
            trends_bundle=trends_bundle, inline_fin_visual_html=fin_visual_by_lang.get(c, ""),
        )
        lang_payloads[c] = {
            "title": str(published_packs[c]["seo_title"]).strip()[:115],
            "body_html": body_html,
            "description": m_desc,
        }

    published_any_this_run = False
    if POST_TO_WEBSITE:
        if not (os.getenv("WEB_GH_TOKEN") or os.getenv("GITHUB_TOKEN") or "").strip():
            log.error("❌ WEB_GH_TOKEN secret is EMPTY — cannot publish to marketmunafa-web!")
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
            log.error("❌ Website publisher returned empty URL for [%s | %s].", mode.upper(), custom_slug)
            return False

        all_urls = (pub_res or {}).get("urls") or {"en": live_url}
        desk_state["thumb_url"] = (pub_res or {}).get("thumbnail") or existing_thumb
        desk_state["slug"] = custom_slug
        desk_state["published_packs"] = published_packs
        desk_state["published_times"] = published_times
        state["desks"][state_slot] = desk_state
        save_pulse_state(state)

        published_any_this_run = True
        log.info("✅ PUBLISHED LIVE [%s] (%d languages: %s) -> %s", mode.upper(), len(ready_langs), "/".join(x.upper() for x in ready_langs), live_url)

        all_langs_done = all(c in ready_langs for c in ACTIVE_LANGS)
        if mode == "upcoming_ipo_review":
            if all_langs_done:
                mark_desk_items_seen(
                    "upcoming_ipo_review",
                    [(f"review|{x.get('review_slug') or custom_slug}", x.get("company", "")) for x in (ctx.get("focused_ipos") or [])],
                )
            mark_ipo_queue_item_published(
                custom_slug,
                live_url=live_url,
                published_langs=ready_langs,
                all_complete=all_langs_done,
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
            state["desks"][state_slot] = desk_state
            save_pulse_state(state)

        if all_langs_done:
            mark_desk_complete_in_db(desk_key, mode, custom_slug, lang_payloads["en"]["title"], live_url)
            if mode == "banking_rbi":
                mark_banking_items_seen(
                    (ctx.get("rbi_and_govt_updates") or [])
                    + (ctx.get("rates_loans_and_cards") or [])
                    + (ctx.get("bank_announcements_and_governance") or [])
                )
            log.info("🎉 ALL %d LANGUAGES COMPLETE for [%s] (%s)!", len(ACTIVE_LANGS), mode.upper(), today_key)
    return published_any_this_run


def main():
    parser = argparse.ArgumentParser(description="Market Munafa Editorial Desk (Manual IPO Review & Today's Official Banking/RBI)")
    parser.add_argument(
        "--mode",
        choices=["upcoming_ipo_review", "banking_rbi"],
        default=os.getenv("PULSE_MODE", "upcoming_ipo_review"),
    )
    parser.add_argument("--force", action="store_true", help="Force re-run for manual testing")
    args = parser.parse_args()
    ist_now = get_ist_now()
    log.info("🕒 Manual Mode: %s | IST: %s", args.mode, ist_now.strftime("%d %b %Y %I:%M %p IST"))
    run_desk(args.mode, force_run=args.force)


if __name__ == "__main__":
    main()
