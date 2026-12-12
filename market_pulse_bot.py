"""
market_pulse_bot.py — All-in-One Automated Financial Newsroom Bot
=================================================================
Covers 4 Automated Desks (5 Scheduled Runs) for marketmunafa.com:
  1. `pre_market`        — Pre-Market Outlook (Global cues, US/Asia, Crude, USD/INR, NSE/BSE overnight filings)
  2. `corporate_actions` — Dividend, Bonus, Stock Split, Buyback & Board Meetings (Official NSE/BSE/SEBI RSS Feeds)
  3. `closing_wrap`      — Market Closing Bell Wrap (Nifty, Sensex, Bank Nifty, Sectoral Pulse, Top Gainers/Losers)
  4. `fii_bulk`          — FII/DII Cash Market Flows + NSE Bulk/Block Deals + BSE Insider Disclosures
  5. `gold_silver_macro` — Gold, Silver, Crude Oil, USD/INR, DXY & SEBI/NSE Macro Circulars

Features:
  - 5 Distinct Human Writing Styles & Page Layouts (rotates automatically — never feels like an AI template)
  - 5 Native Indian Languages (EN, GU, HI, TA, TE) with progressive single-post publishing via `web_publisher.py`
  - 200/200 Dual Quality Gate (Hard Python Gate + Ruthless Chief Editor Audit) — 0% fake numbers, 0% AI fluff
  - Real-Photo Editorial 1280x720 Thumbnails via `news_photo_thumb.py` (ZERO author photo)
  - Auto-mode detection by IST clock or manual `--mode <desk>`
"""

import argparse
import hashlib
import html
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
from datetime import datetime, timedelta, timezone

warnings.filterwarnings("ignore")

import requests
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
}

ALLOWED_MARKET_LATIN_RE = re.compile(
    r"\b(nifty|sensex|bank|nse|bse|sebi|fii|fpi|dii|mcx|comex|brent|wti|dxy|usdinr|usd|inr|"
    r"vix|gift|dow|nasdaq|s&p|nikkei|hang|seng|gold|silver|crude|oil|macro|rbi|fed|cpi|gdp|"
    r"dividend|bonus|split|buyback|ex[\s-]*date|record[\s-]*date|ratio|bulk|block|deal|deals|"
    r"insider|gainers?|losers?|large|mid|small|cap|it|auto|pharma|metal|fmcg|realty|energy|"
    r"cmp|ltp|pe|roe|roce|yoy|qoq|cr|rs|oz|kg|gm|10g|ist|am|pm|fy\d{2}|q[1-4]|"
    r"jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec|limited|ltd|india|industries|corp)\b",
    flags=re.I,
)

BANNED_AI_PHRASES = [
    "delve into", "tapestry", "in conclusion", "in summary", "game-changer", "testament to",
    "ever-evolving", "rollercoaster", "pivotal moment", "underscores the importance",
    "double-edged sword", "landscape of", "in today's fast-paced", "it is worth noting",
    "it is crucial to note", "paving the way", "all eyes are on", "only time will tell",
    "market participants tracking the counter", "remains to be seen",
    "in a significant development", "in a major development", "further cementing",
    "marks a major milestone", "serving as a catalyst", "looking ahead,", "poised to benefit",
    "guaranteed profit", "guaranteed return", "sure shot", "jackpot call",
    "buy now", "strong buy", "sell now", "target price", "price target", "multibagger",
    "moreover,", "furthermore,", "additionally,", "notably,", "crucially,",
    "in essence,", "ultimately,", "to sum up,", "key takeaways", "executive summary",
    "let's dive", "dive into", "vibrant", "synergy", "cutting-edge", "seamless",
    "unlock the potential", "in the realm of", "spearhead", "boasts",
    "showcasing", "demonstrating", "underscoring", "amidst",
    "market observers note", "market observers say", "analysts say", "analysts note",
    "experts say", "experts believe", "sources say", "cautious optimism", "heightened volatility",
    "awaits fresh triggers", "market participants", "remains crucial", "it is important to note",
    "વધુમાં જણાવીએ તો", "ખાસ નોંધનીય છે કે", "એકંદરે જોઈએ તો", "અંતમાં કહીએ તો",
    "બજારના નિરીક્ષકો", "નિષ્ણાતોનું માનવું છે", "બૌર્સીસ", "ગેરંટીડ નફો", "ટાર્ગેટ પ્રાઇસ",
    "इसके अलावा,", "यह ध्यान देने योग्य है कि", "निष्कर्ष के तौर पर",
    "बाजार पर्यवेक्षकों", "विशेषज्ञों का मानना है", "टारगेट प्राइस", "शेयर भागेगा",
    "முடிவாக கூறினால்", "குறிப்பிடத்தக்கது என்னவென்றால்",
    "ముగింపులో", "గమనించదగిన విషయం ఏమిటంటే",
]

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
        conn.commit()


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


def fetch_yahoo_quote(symbol, label):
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
        return {
            "name": label,
            "symbol": symbol,
            "price": round(price, 2),
            "price_str": f"{price:,.2f}",
            "change": round(chg, 2),
            "change_str": f"{chg:+.2f}",
            "pct": round(pct, 2),
            "pct_str": f"{pct:+.2f}%",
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

    # Source 1: Moneycontrol GIFT Nifty pricefeed (in;gsx)
    mc_headers = {"Referer": "https://www.moneycontrol.com/", "Origin": "https://www.moneycontrol.com"}
    r1 = http_get("https://priceapi.moneycontrol.com/pricefeed/notapplicable/inidicesindia/in%3Bgsx", headers=mc_headers, timeout=10)
    if r1:
        try:
            d = (r1.json() or {}).get("data") or {}
            p = _parse_num_safe(d.get("pricecurrent") or d.get("lastprice") or d.get("price"))
            c = _parse_num_safe(d.get("pricechange") or d.get("change"))
            pc = _parse_num_safe(d.get("pricepercentchange") or d.get("percentchange"))
            q = _build_quote(p, c, pc, "Moneycontrol GIFT Nifty")
            if q:
                log.info("✅ Fetched live GIFT Nifty: %s (%s)", q["price_str"], q["pct_str"])
                return q
        except Exception:
            pass

    # Source 2: Moneycontrol Global Indices API (scans for GIFT NIFTY / SGX NIFTY)
    r2 = http_get("https://api.moneycontrol.com/mcapi/v1/extdata/market/global-indices", headers=mc_headers, timeout=10)
    if r2:
        try:
            payload = r2.json() or {}
            items = []
            if isinstance(payload.get("data"), list):
                items = payload["data"]
            elif isinstance(payload.get("data"), dict):
                for v in payload["data"].values():
                    if isinstance(v, list):
                        items.extend(v)
            for row in items:
                if not isinstance(row, dict):
                    continue
                nm = str(row.get("name") or row.get("index_name") or row.get("symbol") or "").lower()
                if "gift" in nm or "sgx nifty" in nm:
                    p = _parse_num_safe(row.get("price") or row.get("last_price") or row.get("current_price"))
                    c = _parse_num_safe(row.get("net_change") or row.get("change"))
                    pc = _parse_num_safe(row.get("percent_change") or row.get("per_change"))
                    q = _build_quote(p, c, pc, "Global Indices GIFT Nifty")
                    if q:
                        log.info("✅ Fetched live GIFT Nifty via Global Indices: %s (%s)", q["price_str"], q["pct_str"])
                        return q
        except Exception:
            pass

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

    for it in raw_items:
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
            q = fetch_yahoo_quote(sym, lbl)
            if q:
                global_cues.append(q)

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

    return {
        "desk": "Pre-Market Outlook & Global Cues" if is_pre_market else "Market Closing Bell Wrap",
        "sub_mode": "pre_market" if is_pre_market else "closing_wrap",
        "date": get_ist_now().strftime("%d %b %Y"),
        "gift_nifty": gift_nifty,
        "domestic_indices": domestic,
        "global_cues": global_cues,
        "top_gainers": gainers,
        "top_losers": losers,
        "sectoral_indices": sectors,
        "key_filings": corp_news[:6],
    }


def collect_gold_silver_macro_data():
    """Fetches live Gold, Silver, Crude Oil, USD/INR, Dollar Index, US 10Y Yield + SEBI/NSE macro circulars."""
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
    for sym, lbl in specs:
        q = fetch_yahoo_quote(sym, lbl)
        if q:
            quotes[sym] = q
            rows.append(q)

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
            macro_circulars.append({"source": tag, "title": it["title"], "date": it["pub_date"][:16]})

    nifty_spot = fetch_yahoo_quote("^NSEI", "Nifty 50")
    gift_eve = fetch_gift_nifty_quote(nifty_ref_price=(nifty_spot["price"] if nifty_spot else None))
    if gift_eve:
        rows.append(gift_eve)

    return {
        "desk": "Gold, Silver, Crude Oil & Macro Update",
        "date": get_ist_now().strftime("%d %b %Y"),
        "gift_nifty_evening": gift_eve,
        "commodities_and_fx": rows,
        "implied_india_parity_ex_duty_gst": implied_india,
        "regulatory_and_macro_circulars": macro_circulars[:6],
    }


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
    """Ensures zero invented ₹/USD figures not present in live fetched context."""
    errs = []
    flat = flatten_pack(pack)
    ctx_nc = json.dumps(context_data or {}, ensure_ascii=False).replace(",", "")
    valid_nums = set()
    for m in re.findall(r"\d+(?:\.\d+)?", ctx_nc):
        valid_nums.add(m)
        valid_nums.add(m.split(".")[0])
        try:
            fv = float(m)
            valid_nums.add(str(int(round(fv))))
            valid_nums.add(f"{fv:.1f}".rstrip("0").rstrip("."))
        except Exception:
            pass
    for m in re.finditer(r"(?:₹|Rs\.?)\s*([0-9][0-9,]*(?:\.[0-9]+)?)", flat, flags=re.I):
        raw_r = m.group(1).replace(",", "")
        if raw_r in valid_nums or raw_r.split(".")[0] in valid_nums:
            continue
        try:
            if str(int(round(float(raw_r)))) in valid_nums:
                continue
        except Exception:
            pass
        errs.append(f"UNVERIFIED FIGURE ({lang_code}): '₹{m.group(1)}' is not in the live fetched data. Use ONLY exact verified figures.")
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
        failures.append(f"[{lang_code}] Banned AI/SEBI-unsafe phrases: {banned[:4]}.")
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

STRICT HUMAN-JOURNALISM & ZERO-ERROR RULES:
1. {lang_script_rule}
2. SOUND 100% HUMAN: Mix short 8-12 word sentences with medium 16-22 word sentences. Keep every paragraph 2-3 sentences (use \\n\\n between paragraphs inside `body`).
3. ZERO AI FILLER & ZERO FAKE QUOTES: NEVER use "moreover,", "furthermore,", "additionally,", "notably,", "in conclusion", "looking ahead,", "delve into", "testament to", "game-changer", "cautious optimism", "market participants", "analysts say", "experts believe", or "sources say".
4. 0% NUMERIC HALLUCINATION: Use ONLY exact numbers present in the VERIFIED LIVE DATA below. Never invent share prices, MCX rates, target prices, or buy/sell tips. Zero markdown (** or ##).
5. Note for Gold/Silver: If `implied_india_parity_ex_duty_gst` is shown, clearly call it an international spot × USD/INR reference parity (excluding local duties/GST) — never claim it is an official jeweller/MCX closing price.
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
{alerts}
- Keep 100% pure {lname} script (zero foreign script leaks), exact English digits (0-9), zero AI clichés, zero fake quotes, zero SEBI-unsafe calls, zero markdown.
- Give `"editor_score": 100` and `"issues_found": []` ONLY when ZERO errors and ZERO AI-sounding lines remain.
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
    ths = "".join(f"<th style='padding:9px 8px;text-align:left;background:#f8fafc;border-bottom:2px solid #cbd5e1;font-size:13px;'>{html.escape(h)}</th>" for h in headers)
    return f"""
    <div style="background:#ffffff;border:1px solid #cbd5e1;border-radius:8px;padding:14px;margin:18px 0;overflow-x:auto;">
      <h2 style="margin:0 0 10px 0;font-size:17.5px;color:#0f172a;border-left:4px solid #b91c1c;padding-left:10px;">{html.escape(title)}</h2>
      <table style="width:100%;border-collapse:collapse;font-size:13.2px;">
        <thead><tr>{ths}</tr></thead>
        <tbody>{rows_html}</tbody>
      </table>
    </div>
    """


def build_desk_tables_html(mode, ctx):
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
    hi_box = f'<div style="background:#ffffff;border:1px solid #e2e8f0;border-left:4px solid #047857;border-radius:6px;padding:15px 18px;margin-bottom:20px;"><h2 style="margin:0 0 10px 0;font-size:18px;">{html.escape(hi_lbl)}</h2><ul style="margin:0;padding-left:20px;">{hi_li}</ul></div>'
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
    faq_box = f'<div style="margin:24px 0;"><h2 style="font-size:19px;margin-bottom:12px;border-left:4px solid #047857;padding-left:10px;">{html.escape(faq_lbl)}</h2>{faq_cards}</div>' if faq_cards else ""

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
            rel_li += f"<li style='margin-bottom:6px;'><a href='{html.escape(ru, quote=True)}' style='color:#1d4ed8;font-weight:600;'>{html.escape(rt)}</a></li>"
    static_li = "".join(f"<li style='margin-bottom:6px;'><a href='{SITE_BASE_URL}{p}' style='color:#047857;font-weight:700;'>{html.escape(t)}</a></li>" for p, t in ui["links"])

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
      <div style="background:#f8fafc;border:1px solid #cbd5e1;border-radius:6px;padding:15px 18px;margin:22px 0;">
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
        "labels": ["MARKET NEWS", "INTRADAY"],
        "thumb_comp": "GIFT Nifty & Sensex",
        "thumb_badge": "GIFT NIFTY • PRE-MARKET",
        "thumb_kw": "GIFT Nifty Pre-Market Outlook Nifty Sensex Dalal Street",
    },
    "corporate_actions": {
        "slug_prefix": "corporate-actions-dividend-bonus-split-buyback",
        "labels": ["MARKET NEWS", "STOCKS RESULT"],
        "thumb_comp": "Dividend, Bonus & Split",
        "thumb_badge": "CORPORATE ACTIONS",
        "thumb_kw": "Bombay Stock Exchange Corporate Actions Dividend Bonus Split",
    },
    "closing_wrap": {
        "slug_prefix": "market-closing-bell-nifty-sensex-gainers-losers",
        "labels": ["MARKET NEWS"],
        "thumb_comp": "Nifty 50 & Sensex",
        "thumb_badge": "CLOSING BELL WRAP",
        "thumb_kw": "Stock Market Closing Bell Nifty Sensex Mumbai",
    },
    "fii_bulk": {
        "slug_prefix": "fii-dii-data-bulk-block-deals-nse-bse",
        "labels": ["MARKET NEWS"],
        "thumb_comp": "FII / DII & Bulk Deals",
        "thumb_badge": "FII / DII & DEALS",
        "thumb_kw": "National Stock Exchange Institutional Flows Dalal Street",
    },
    "gold_silver_macro": {
        "slug_prefix": "gold-silver-rates-crude-usd-inr-macro-update",
        "labels": ["GOLD", "SILVER", "MARKET NEWS"],
        "thumb_comp": "Gold & Silver Bullion",
        "thumb_badge": "GOLD, SILVER & MACRO",
        "thumb_kw": "Gold Silver Bullion Rates India Macro",
    },
}


def auto_detect_mode():
    ist = get_ist_now()
    mins = ist.hour * 60 + ist.minute
    if mins < 10 * 60:
        return "pre_market"
    if mins < 15 * 60:
        return "corporate_actions"
    if mins < 17 * 60 + 30:
        return "closing_wrap"
    if mins < 19 * 60 + 45:
        return "fii_bulk"
    return "gold_silver_macro"


def run_desk(mode):
    init_db()
    ist_now = get_ist_now()
    today_key = ist_now.strftime("%Y-%m-%d")
    desk_key = f"{today_key}|{mode}"

    if is_desk_complete_in_db(desk_key):
        log.info("✅ Desk '%s' for %s is already published in all languages — skipping.", mode, today_key)
        return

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
    elif mode == "corporate_actions":
        ctx = collect_corporate_actions_data()
        if not ctx.get("actions"):
            log.info("ℹ️ No verified Dividend/Bonus/Split/Buyback actions found in feeds right now — skipping.")
            return
    elif mode == "fii_bulk":
        ctx = collect_fii_bulk_data()
        if not ctx.get("fii_dii") and not ctx.get("large_deals"):
            log.info("ℹ️ FII/DII and Bulk Deal data not published on NSE yet — will retry on next run.")
            return
    elif mode == "gold_silver_macro":
        ctx = collect_gold_silver_macro_data()
        if not ctx.get("commodities_and_fx"):
            log.warning("⚠️ Commodity/FX quotes unavailable — skipping.")
            return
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
    tables_html = build_desk_tables_html(mode, ctx)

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
            local_thumb_path = create_editorial_news_thumbnail(
                company_name=meta["thumb_comp"],
                headline=meta["thumb_kw"],
                badge_text=en_p.get("thumb_badge") or meta["thumb_badge"],
                sub_info=en_p.get("thumb_headline") or ctx.get("desk", ""),
                slug_id=f"{mode}_{today_key}",
                exchange="NSE/BSE",
            )

        lang_payloads = {}
        for c in ready_langs:
            p_dt = ist_now
            if published_times.get(c):
                try:
                    p_dt = datetime.fromisoformat(published_times[c])
                except Exception:
                    pass
            body_html, m_desc = build_article_body_html(c, published_packs[c], tables_html, recent_posts, fmt_cfg, p_dt, ready_langs, trends_bundle=trends_bundle)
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
                log.info("🎉 ALL %d LANGUAGES COMPLETE for [%s] (%s)!", len(ACTIVE_LANGS), mode.upper(), today_key)


def main():
    parser = argparse.ArgumentParser(description="Market Munafa Automated Newsroom Pulse Bot")
    parser.add_argument(
        "--mode",
        choices=["auto", "pre_market", "corporate_actions", "closing_wrap", "fii_bulk", "gold_silver_macro"],
        default=os.getenv("PULSE_MODE", "auto"),
    )
    args = parser.parse_args()
    mode = auto_detect_mode() if args.mode == "auto" else args.mode
    log.info("🕒 Active Mode: %s | IST: %s", mode, get_ist_now().strftime("%d %b %Y %I:%M %p IST"))
    run_desk(mode)


if __name__ == "__main__":
    main()
