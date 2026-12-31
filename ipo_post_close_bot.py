#!/usr/bin/env python3
"""
ipo_post_close_bot.py
=====================
Automated IPO Closing-Day Fundamental Strategy Bot for Market Munafa.

Runs on the day an IPO's bidding closes (after 5:00 PM IST) using verified
scorecard data from `data/ipo-fundamentals.json`:
  - POSITIVE / STRONG IPOs:
      * Allotted Investors: Could selling early be a mistake? Why fundamentals support long-term holding vs listing-day booking.
      * Unallotted Investors: Missed allotment? Evaluating post-listing entry based on valuation vs peers & business quality.
  - BALANCED / MIXED IPOs:
      * Objective Hold vs Listing-Gain framing + when post-listing entry makes sense vs waiting.
  - NEGATIVE / CAUTIOUS / HIGH-RISK IPOs:
      * Allotted Investors: Why holding for the long term carries fundamental/valuation risks.
      * Unallotted Investors: Missed allotment? Why chasing right after listing needs caution.

Features:
  - 100% verified numbers strictly from `data/ipo-fundamentals.json` (zero hallucination).
  - Live Google Trends & Historical IPO Search Keyword Mining (EN + HI) focusing on real
    post-close investor queries ("hold or sell", "buy after listing", "long term", etc.).
  - Cloudflare Workers AI Thumbnail Generator (`1280x720` via Worker URL or CF REST API + Pillow polish).
  - Native English + Hindi articles with distinct titles, distinct SEO slugs, and the clean
    Full-Post Google Translate Switcher (30+ languages including Gujarati, Marathi, Tamil, Telugu).
  - Permanent SQLite + Live Website deduplication so no IPO post-close guide ever duplicates.
"""

import argparse
import base64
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
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone

import requests
from google import genai
from google.genai import types

try:
    from PIL import Image, ImageDraw, ImageFont
except ImportError:
    Image = ImageDraw = ImageFont = None

from web_publisher import (
    fetch_existing_posts,
    publish_multilingual_to_website,
)

# ==============================================================================
# 1. CONFIGURATION
# ==============================================================================
IST_TZ = timezone(timedelta(hours=5, minutes=30))
SITE_BASE_URL = (os.getenv("SITE_BASE_URL") or "https://marketmunafa.com").strip('"\' ').rstrip("/")
SITE_LOGO_URL = os.getenv("SITE_LOGO_URL", f"{SITE_BASE_URL}/logo.png").strip('"\' ')
AUTHOR_NAME = os.getenv("AUTHOR_NAME", "Sachin Patel").strip('"\' ')
WEB_REPO = os.getenv("WEB_REPO", "sr9429743686/marketmunafa-web").strip('"\' ')
WEB_BRANCH = os.getenv("WEB_BRANCH", "main").strip('"\' ')

ACTIVE_MODEL = os.getenv("GEMINI_MODEL", "gemini-3.5-flash-lite").strip('"\' ')
FALLBACK_MODEL = os.getenv("GEMINI_FALLBACK_MODEL", "gemini-2.5-flash").strip('"\' ')

# Cloudflare AI Thumbnail Configuration
CF_THUMB_WORKER_URL = (
    os.getenv("CF_THUMB_WORKER_URL")
    or "https://mm-thumb-ai.sr9429743686.workers.dev"
).strip('"\' ').rstrip("/")
CF_THUMB_SECRET = os.getenv("CF_THUMB_SECRET", "").strip('"\' ')
CF_ACCOUNT_ID = os.getenv("CF_ACCOUNT_ID", "").strip('"\' ')
CF_API_TOKEN = os.getenv("CF_API_TOKEN", "").strip('"\' ')
CF_IMAGE_MODEL = os.getenv("CF_IMAGE_MODEL", "@cf/black-forest-labs/flux-1-schnell").strip('"\' ')
CF_THUMB_PURE_PHOTO = os.getenv("CF_THUMB_PURE_PHOTO", "false").strip().lower() in ("1", "true", "yes")

TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip('"\' ')
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "").strip('"\' ')
SEND_TO_TELEGRAM = os.getenv("SEND_TO_TELEGRAM", "true").strip().lower() not in ("0", "false", "no")
POST_TO_WEBSITE = os.getenv("POST_TO_WEBSITE", "true").strip().lower() not in ("0", "false", "no")

DB_PATH = os.getenv("IPO_POST_CLOSE_DB", "ipo_post_close_seen.sqlite3").strip()
THUMB_DIR = "thumbnails"
os.makedirs(THUMB_DIR, exist_ok=True)

# Publish Native EN + HI by default; Gujarati/Marathi/Tamil/Telugu & 30+ languages via clean Full-Post Google Translate
ALL_SUPPORTED_LANGS = ("en", "hi")
_env_langs = [x.strip().lower() for x in os.getenv("PUBLISH_LANGS", "en,hi").split(",") if x.strip()]
ACTIVE_LANGS = tuple(lc for lc in ALL_SUPPORTED_LANGS if lc in _env_langs) or ("en", "hi")
if "en" not in ACTIVE_LANGS:
    ACTIVE_LANGS = ("en",) + ACTIVE_LANGS

MAX_POSTS_PER_RUN = max(1, int(os.getenv("MAX_IPO_POST_CLOSE_PER_RUN", "3")))
MIN_CLOSE_HOUR_IST = int(os.getenv("IPO_POST_CLOSE_MIN_HOUR_IST", "17"))  # 5:00 PM IST after bidding closes

HTTP_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
    "Accept": "application/json, application/xml, text/xml, */*;q=0.8",
    "Accept-Language": "en-IN,en;q=0.9",
}

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(message)s")
log = logging.getLogger("ipo_post_close_bot")

# ==============================================================================
# 2. LANGUAGE METADATA & CLEAN FULL-POST GOOGLE TRANSLATE ENGINE
# ==============================================================================
LANG_UI = {
    "en": {
        "name": "English",
        "btn": "English",
        "in_lang": "en-IN",
        "font_css": "'Inter', -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, Arial, sans-serif",
        "kicker_pos": "Post-Close IPO Strategy • Hold vs Sell & Post-Listing Analysis",
        "kicker_bal": "Post-Close IPO Strategy • Listing Gains vs Long-Term Check",
        "kicker_neg": "Post-Close IPO Risk Watch • Long-Term Caution & Valuation Check",
        "highlights_title": "Key Investor Takeaways After IPO Close",
        "scorecard_title": "Verified Fundamental & Valuation Scorecard",
        "th_param": "Fundamental Parameter",
        "th_fig": "Verified Figure",
        "th_read": "Reading",
        "th_score": "Score",
        "total_lbl": "Total Fundamental Score",
        "peer_title": "Listed Peer Valuation Comparison",
        "peer_cols": ["Peer Company", "P/E Ratio", "ROE (%)", "Revenue"],
        "pros_title": "Why Fundamentals Support Holding / Tracking",
        "cons_title": "Key Risks & Reasons to Be Careful",
        "faq_title": "Frequently Asked Questions (After IPO Close)",
        "q_prefix": "Q:",
        "also_read": "Also Read on Market Munafa",
        "orig_review_lbl": "Read Full Fundamental IPO Review & 3-Year Financials",
        "hub_lbl": "IPO Fundamental & Valuation Scorecard Hub (Mainboard & SME)",
        "orders_lbl": "Live Corporate Order Wins Tracker",
        "results_lbl": "Quarterly Financial Results Dashboard",
        "tools_lbl": "Free Stock Average & Valuation Calculators",
        "disclaimer_lbl": "Disclaimer",
        "disclaimer_txt": "This post-close IPO analysis is prepared strictly from verified SEBI/NSE/BSE filing data and Market Munafa's objective fundamental scorecard for educational and informational purposes only. It is not SEBI-registered investment advice or a direct buy, sell, or hold call. Listing prices also depend on institutional demand and overall market sentiment.",
        "row_lbls": {
            "valuation": "Valuation (P/E vs Peers)",
            "growth": "Revenue & PAT Growth (YoY)",
            "profitability": "Profitability (ROE & Margin)",
            "debt_cfo": "Debt & Cash Flow Check",
            "issue_structure": "Issue Structure (Fresh vs OFS)",
            "quality_balance": "Earnings Consistency",
        },
    },
    "hi": {
        "name": "Hindi",
        "btn": "हिन्दी",
        "in_lang": "hi-IN",
        "font_css": "'Inter', 'Noto Sans Devanagari', -apple-system, BlinkMacSystemFont, sans-serif",
        "kicker_pos": "IPO क्लोज़ होने के बाद रणनीति • होल्ड करें या बेचें और लिस्टिंग के बाद खरीदें?",
        "kicker_bal": "IPO क्लोज़ होने के बाद विश्लेषण • लिस्टिंग गेन बनाम लॉन्ग टर्म",
        "kicker_neg": "IPO क्लोज़ रिस्क चेक • लॉन्ग टर्म होल्डिंग और वैल्यूएशन की हकीकत",
        "highlights_title": "IPO बंद होने के बाद निवेशकों के लिए बड़ी बातें",
        "scorecard_title": "वेरिफाइड फंडामेंटल और वैल्यूएशन स्कोरकार्ड",
        "th_param": "फंडामेंटल पैरामीटर",
        "th_fig": "वेरिफाइड आंकड़ा",
        "th_read": "आकलन",
        "th_score": "स्कोर",
        "total_lbl": "कुल फंडामेंटल स्कोर",
        "peer_title": "लिस्टेड पीयर कंपनियों से तुलना",
        "peer_cols": ["पीयर कंपनी", "P/E रेशियो", "ROE (%)", "रेवेन्यू"],
        "pros_title": "फंडामेंटल के मजबूत पहलू (क्या अच्छा है?)",
        "cons_title": "मुख्य जोखिम और सावधानी के बिंदु (कहां खतरा है?)",
        "faq_title": "IPO बंद होने के बाद निवेशकों के अहम सवाल (FAQs)",
        "q_prefix": "प्र:",
        "also_read": "Market Munafa पर यह भी पढ़ें",
        "orig_review_lbl": "पूरा फंडामेंटल IPO रिव्यू और 3 साल के वित्तीय आंकड़े पढ़ें",
        "hub_lbl": "IPO फंडामेंटल और वैल्यूएशन स्कोरकार्ड हब (Mainboard व SME)",
        "orders_lbl": "लाइव कॉर्पोरेट ऑर्डर ट्रैकर",
        "results_lbl": "तिमाही नतीजे डैशबोर्ड",
        "tools_lbl": "फ्री स्टॉक एवरेज और कैलकुलेटर टूल्स",
        "disclaimer_lbl": "डिस्क्लेमर",
        "disclaimer_txt": "यह पोस्ट-क्लोज़ IPO विश्लेषण केवल आधिकारिक SEBI/NSE/BSE फाइलिंग और Market Munafa के डेटा-आधारित फंडामेंटल स्कोरकार्ड पर आधारित शैक्षणिक जानकारी है। यह कोई SEBI-रजिस्टर्ड निवेश सलाह या सीधे खरीदने, बेचने या होल्ड करने की सिफारिश नहीं है।",
        "row_lbls": {
            "valuation": "वैल्यूएशन (P/E बनाम पीयर्स)",
            "growth": "रेवेन्यू और PAT ग्रोथ (YoY)",
            "profitability": "मुनाफा क्षमता (ROE और मार्जिन)",
            "debt_cfo": "कर्ज और कैश फ्लो चेक",
            "issue_structure": "इश्यू स्ट्रक्चर (Fresh बनाम OFS)",
            "quality_balance": "कमाई की निरंतरता",
        },
    },
}

MM_GT_QUICK_LANGS = [
    ("gu", "ગુજરાતી"),
    ("mr", "मराठी"),
    ("bn", "বাংলা"),
    ("ta", "தமிழ்"),
    ("te", "తెలుగు"),
    ("kn", "ಕನ್ನಡ"),
    ("ml", "മലയാളം"),
    ("ur", "اردو"),
]

MM_GT_MORE_LANGS = [
    ("pa", "ਪੰਜਾਬੀ (Punjabi)"),
    ("or", "ଓଡ଼ିଆ (Odia)"),
    ("as", "অসমীয়া (Assamese)"),
    ("ne", "नेपाली (Nepali)"),
    ("gom", "कोंकणी (Konkani)"),
    ("mai", "मैथिली (Maithili)"),
    ("doi", "डोगरी (Dogri)"),
    ("sa", "संस्कृतम् (Sanskrit)"),
    ("sd", "सिंधी (Sindhi)"),
    ("bho", "भोजपुरी (Bhojpuri)"),
    ("mni-Mtei", "Manipuri (Meiteilon)"),
    ("lus", "Mizo"),
    ("ar", "العربية (Arabic)"),
    ("es", "Español (Spanish)"),
    ("fr", "Français (French)"),
    ("de", "Deutsch (German)"),
    ("ja", "日本語 (Japanese)"),
    ("zh-CN", "中文 (Chinese)"),
    ("ko", "한국어 (Korean)"),
    ("ru", "Русский (Russian)"),
    ("pt", "Português (Portuguese)"),
    ("id", "Bahasa Indonesia"),
    ("tr", "Türkçe (Turkish)"),
    ("th", "ไทย (Thai)"),
    ("vi", "Tiếng Việt (Vietnamese)"),
    ("sw", "Kiswahili (Swahili)"),
]

MM_GT_ALL_CODES = ",".join([c for c, _ in MM_GT_QUICK_LANGS + MM_GT_MORE_LANGS])

MM_GT_SCRIPT_TEMPLATE = r"""<script>
(function(){
  var SRC_LANG = __MM_SRC_LANG__;
  var INC_LANGS = __MM_INC_LANGS__;
  if(window.__MM_GT_ENGINE_INIT__) return;
  window.__MM_GT_ENGINE_INIT__ = true;

  var gtScriptLoaded = false;
  var pendingTarget = "";

  function mmProtectSiteChromeOnly(){
    document.querySelectorAll(".ticker, .ticker-bar, .market-ticker, [class*='ticker'], header.masthead, .edition-bar, .section-strip, nav.mm-langbar, .ftr-title, svg, code").forEach(function(el){
      el.classList.add("notranslate");
      el.setAttribute("translate", "no");
    });
  }

  function setCookieAll(val){
    var exp = val ? "" : "; expires=Thu, 01 Jan 1970 00:00:00 GMT";
    document.cookie = "googtrans=" + val + exp + "; path=/";
    var h = location.hostname || "";
    if(h && h.indexOf(".") !== -1){
      document.cookie = "googtrans=" + val + exp + "; path=/; domain=" + h;
      var parts = h.split(".");
      if(parts.length >= 2){
        document.cookie = "googtrans=" + val + exp + "; path=/; domain=." + parts.slice(-2).join(".");
      }
    }
  }

  function getGtCookieLang(){
    var m = document.cookie.match(/(?:^|;\s*)googtrans=\/[^\/]+\/([^;\s]+)/);
    return m ? decodeURIComponent(m[1]) : "";
  }

  function updateActiveUi(lang){
    document.querySelectorAll(".mm-langbar .mm-gt-btn").forEach(function(el){
      el.classList.toggle("mm-gt-active", el.getAttribute("data-mm-lang") === lang);
    });
    document.querySelectorAll(".mm-gt-select, #mm-top-gt-select").forEach(function(sel){
      var foundOpt = Array.prototype.some.call(sel.options, function(o){ return o.value === lang; });
      sel.value = foundOpt ? lang : "";
    });
    var st = document.getElementById("mm-gt-status");
    var stTxt = document.getElementById("mm-gt-status-txt");
    if(st && stTxt){
      if(lang && lang !== SRC_LANG){
        stTxt.textContent = "Google Translate (" + lang.toUpperCase() + ")";
        st.style.display = "block";
      } else {
        st.style.display = "none";
      }
    }
  }

  function applyCombo(targetLang, tries){
    var combo = document.querySelector("#mm_gt_host select.goog-te-combo, select.goog-te-combo");
    if(combo){
      combo.value = targetLang;
      combo.dispatchEvent(new Event("change", { bubbles: true }));
      updateActiveUi(targetLang);
      return;
    }
    if(tries > 0){
      setTimeout(function(){ applyCombo(targetLang, tries - 1); }, 250);
    }
  }

  window.mmGtInit = function(){
    if(window.google && google.translate && google.translate.TranslateElement){
      var host = document.getElementById("mm_gt_host");
      if(!host){
        host = document.createElement("div");
        host.id = "mm_gt_host";
        host.className = "notranslate";
        host.setAttribute("translate", "no");
        host.style.cssText = "display:none !important;position:absolute;left:-9999px;";
        document.body.appendChild(host);
      }
      new google.translate.TranslateElement({
        pageLanguage: SRC_LANG,
        includedLanguages: INC_LANGS,
        autoDisplay: false
      }, "mm_gt_host");
      if(pendingTarget){
        var t = pendingTarget;
        pendingTarget = "";
        applyCombo(t, 28);
      }
    }
  };

  function loadGtScript(){
    if(gtScriptLoaded) return;
    gtScriptLoaded = true;
    var s = document.createElement("script");
    s.src = "https://translate.google.com/translate_a/element.js?cb=mmGtInit";
    s.async = true;
    document.head.appendChild(s);
  }

  window.mmClearGtCookie = function(){ setCookieAll(""); };

  window.mmResetOriginalLang = function(){
    setCookieAll("");
    updateActiveUi(SRC_LANG);
    var combo = document.querySelector("#mm_gt_host select.goog-te-combo, select.goog-te-combo");
    if(combo){
      combo.value = SRC_LANG;
      combo.dispatchEvent(new Event("change", { bubbles: true }));
    }
    if(document.documentElement.classList.contains("translated-ltr") || document.documentElement.classList.contains("translated-rtl")){
      location.reload();
    }
  };

  window.mmTranslateTo = function(targetLang){
    if(!targetLang || targetLang === SRC_LANG){
      window.mmResetOriginalLang();
      return;
    }
    mmProtectSiteChromeOnly();
    setCookieAll("/" + SRC_LANG + "/" + targetLang);
    updateActiveUi(targetLang);
    var combo = document.querySelector("#mm_gt_host select.goog-te-combo, select.goog-te-combo");
    if(combo){
      applyCombo(targetLang, 10);
    } else {
      pendingTarget = targetLang;
      loadGtScript();
    }
  };

  var existingLang = getGtCookieLang();
  if(existingLang && existingLang !== SRC_LANG){
    if(document.readyState === "loading"){
      document.addEventListener("DOMContentLoaded", function(){ window.mmTranslateTo(existingLang); });
    } else {
      window.mmTranslateTo(existingLang);
    }
  }
})();
</script>"""


def build_mm_translator_css_and_bar(lang_code, active_langs):
    native_btns = []
    for code in active_langs:
        lbl = LANG_UI[code]["btn"]
        if code == lang_code:
            native_btns.append(
                f'<button type="button" class="mm-gt-btn mm-gt-native mm-gt-active" data-mm-lang="{code}" '
                f'aria-current="page" onclick="mmResetOriginalLang()">{html.escape(lbl)}</button>'
            )
        else:
            native_btns.append(
                f'<a class="mm-gt-btn mm-gt-native" data-mm-lang="{code}" href="__MM_URL_{code.upper()}__" '
                f'hreflang="{LANG_UI[code]["in_lang"]}" onclick="mmClearGtCookie()">{html.escape(lbl)}</a>'
            )

    quick_btns = [
        f'<button type="button" class="mm-gt-btn mm-gt-pill" data-mm-lang="{code}" '
        f'onclick="mmTranslateTo(\'{code}\')">{html.escape(lbl)}</button>'
        for code, lbl in MM_GT_QUICK_LANGS
        if code not in active_langs
    ]
    more_opts = ['<option value="">🌐 अन्य भाषा / More Languages ▾</option>'] + [
        f'<option value="{code}">{html.escape(lbl)}</option>'
        for code, lbl in MM_GT_MORE_LANGS
        if code not in active_langs
    ]
    more_select = (
        '<select class="mm-gt-select" aria-label="Select Language to Translate" '
        'onchange="if(this.value){mmTranslateTo(this.value);}">'
        + "".join(more_opts)
        + "</select>"
    )

    gt_css = """
  .goog-te-banner-frame, iframe.goog-te-banner-frame, .VIpgJd-ZVi9od-ORHb-OEVmcd, .skiptranslate > iframe { display:none !important; visibility:hidden !important; height:0 !important; }
  body { top:0 !important; position:static !important; }
  #goog-gt-tt, .goog-te-balloon-frame, .VIpgJd-ZVi9od-aZ2wEe-wOHMyf { display:none !important; }
  .goog-text-highlight { background:transparent !important; box-shadow:none !important; }
  .mm-langbar { display:flex; flex-direction:column; gap:8px; align-items:center; background:#f8fafc; padding:11px 12px; border-radius:10px; border:1px solid #e2e8f0; margin-bottom:18px; }
  .mm-langbar-row { display:flex; flex-wrap:wrap; gap:7px; justify-content:center; align-items:center; width:100%; }
  .mm-gt-btn { padding:7px 13px; border:1.5px solid #cbd5e1; border-radius:7px; background:#ffffff; color:#0f172a; font-weight:700; font-size:13.5px; text-decoration:none; cursor:pointer; line-height:1.25; font-family:inherit; display:inline-flex; align-items:center; transition:all 0.15s ease; }
  .mm-gt-btn:hover { border-color:#0f172a; }
  .mm-gt-btn.mm-gt-active { background:#0f172a !important; border-color:#0f172a !important; color:#ffffff !important; }
  .mm-gt-select { padding:7px 11px; border:1.5px solid #cbd5e1; border-radius:7px; background:#ffffff; color:#0f172a; font-weight:700; font-size:13px; cursor:pointer; max-width:230px; font-family:inherit; }
  .mm-gt-status { display:none; font-size:12px; color:#475569; text-align:center; line-height:1.45; }
  .mm-gt-status button { margin-left:8px; padding:2px 8px; border-radius:5px; border:1px solid #cbd5e1; background:#ffffff; color:#b91c1c; font-weight:700; font-size:11.5px; cursor:pointer; }
  body.dark-mode .mm-langbar { background:#161d28 !important; border-color:#253041 !important; }
  body.dark-mode .mm-gt-btn, body.dark-mode .mm-gt-select { background:#0f141c !important; color:#e2e8f0 !important; border-color:#334155 !important; }
  body.dark-mode .mm-gt-btn.mm-gt-active { background:#ef4444 !important; border-color:#ef4444 !important; color:#ffffff !important; }
  body.dark-mode .mm-gt-status { color:#94a3b8 !important; }
  body.dark-mode .mm-gt-status button { background:#0f141c !important; border-color:#334155 !important; color:#f87171 !important; }
"""
    nav_html = (
        '<nav class="mm-langbar notranslate" translate="no" aria-label="Language & Translator Switcher">'
        '<div class="mm-langbar-row">'
        + "".join(native_btns)
        + "".join(quick_btns)
        + more_select
        + '</div>'
        '<div id="mm-gt-status" class="mm-gt-status notranslate" translate="no">'
        '<span id="mm-gt-status-txt"></span>'
        '<button type="button" onclick="mmResetOriginalLang()">Reset / Original</button>'
        '</div>'
        '</nav>'
        '<div id="mm_gt_host" class="notranslate" translate="no" style="display:none !important;position:absolute;left:-9999px;"></div>'
    )
    gt_script = (
        MM_GT_SCRIPT_TEMPLATE
        .replace("__MM_SRC_LANG__", json.dumps("hi" if lang_code == "hi" else "en"))
        .replace("__MM_INC_LANGS__", json.dumps(MM_GT_ALL_CODES))
    )
    return gt_css, nav_html, gt_script


# ==============================================================================
# 3. DATE PARSING, DB DEDUP & HUB DATA FETCHER
# ==============================================================================
def get_ist_now() -> datetime:
    return datetime.now(IST_TZ)


def init_db():
    conn = sqlite3.connect(DB_PATH)
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS post_close_published (
            ipo_key TEXT PRIMARY KEY,
            company TEXT,
            close_date TEXT,
            en_slug TEXT,
            hi_slug TEXT,
            stance TEXT,
            published_at TEXT
        )
        """
    )
    conn.commit()
    return conn


def _norm_company_key(name: str) -> str:
    s = re.sub(
        r"\b(limited|ltd|private|pvt|india|industries|technologies|infra|ipo|sme|review|drhp|udrhp|rhp)\b",
        " ",
        str(name or "").lower(),
    )
    return re.sub(r"[^a-z0-9]+", "", s).strip()[:32]


def is_ipo_post_close_done(conn, ipo_key: str, close_ymd: str) -> bool:
    cur = conn.execute(
        "SELECT 1 FROM post_close_published WHERE ipo_key = ? OR (ipo_key LIKE ? AND close_date = ?) LIMIT 1",
        (f"{ipo_key}|{close_ymd}", f"{ipo_key}|%", close_ymd),
    )
    return cur.fetchone() is not None


def mark_ipo_post_close_done(conn, ipo_key: str, company: str, close_ymd: str, en_slug: str, hi_slug: str, stance: str):
    conn.execute(
        """
        INSERT OR REPLACE INTO post_close_published
        (ipo_key, company, close_date, en_slug, hi_slug, stance, published_at)
        VALUES (?, ?, ?, ?, ?, ?, ?)
        """,
        (f"{ipo_key}|{close_ymd}", company[:80], close_ymd, en_slug, hi_slug, stance, get_ist_now().isoformat(timespec="seconds")),
    )
    conn.commit()


def is_blank_or_tba(raw) -> bool:
    s = str(raw or "").strip()
    return not s or bool(
        re.match(
            r"^(tba|tbd|-|–|—|n/?a|null|none|upcoming|expected|awaited|soon|to\s+be\s+announced|not\s+announced|check\s+review)$",
            s,
            flags=re.I,
        )
    )


def parse_ipo_date(raw: str, fallback_year: int | None = None):
    s = re.sub(r"(\d{1,2})(?:st|nd|rd|th)\b", r"\1", str(raw or ""), flags=re.I)
    s = re.sub(r"['’](\d{2})\b", r" 20\1", s).replace(",", " ")
    s = " ".join(s.split()).strip()
    if is_blank_or_tba(s):
        return None
    months = {"jan": 1, "feb": 2, "mar": 3, "apr": 4, "may": 5, "jun": 6, "jul": 7, "aug": 8, "sep": 9, "oct": 10, "nov": 11, "dec": 12}

    m_iso = re.search(r"(\d{4})[-/.](\d{1,2})[-/.](\d{1,2})", s)
    if m_iso:
        try:
            return datetime(int(m_iso.group(1)), int(m_iso.group(2)), int(m_iso.group(3))).date()
        except Exception:
            pass

    m_dmy = re.search(r"\b(\d{1,2})[\s\-/.]+([a-z]{3,9})[\s\-/.]+(\d{2,4})\b", s, flags=re.I)
    if m_dmy:
        mm = months.get(m_dmy.group(2)[:3].lower())
        yy = (2000 + int(m_dmy.group(3))) if len(m_dmy.group(3)) == 2 else int(m_dmy.group(3))
        if mm:
            try:
                return datetime(yy, mm, int(m_dmy.group(1))).date()
            except Exception:
                pass

    m_mdy = re.search(r"\b([a-z]{3,9})[\s\-/.]+(\d{1,2})[\s\-/.]+(\d{2,4})\b", s, flags=re.I)
    if m_mdy:
        mm = months.get(m_mdy.group(1)[:3].lower())
        yy = (2000 + int(m_mdy.group(3))) if len(m_mdy.group(3)) == 2 else int(m_mdy.group(3))
        if mm:
            try:
                return datetime(yy, mm, int(m_mdy.group(2))).date()
            except Exception:
                pass

    m_num = re.search(r"\b(\d{1,2})[\-/.](\d{1,2})[\-/.](\d{2,4})\b", s)
    if m_num:
        yy = (2000 + int(m_num.group(3))) if len(m_num.group(3)) == 2 else int(m_num.group(3))
        try:
            return datetime(yy, int(m_num.group(2)), int(m_num.group(1))).date()
        except Exception:
            pass

    if re.match(r"^(?:jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\s+2[4-9]$", s, flags=re.I):
        return None

    ref_yr = fallback_year or get_ist_now().year
    m_dmy2 = re.search(r"\b(\d{1,2})[\s\-/.]+([a-z]{3,9})\b", s, flags=re.I)
    if m_dmy2:
        mm = months.get(m_dmy2.group(2)[:3].lower())
        if mm:
            try:
                return datetime(ref_yr, mm, int(m_dmy2.group(1))).date()
            except Exception:
                pass
    return None


def extract_open_close_dates(item: dict):
    upd_d = parse_ipo_date(str(item.get("updated_at") or item.get("iso_date") or ""))
    ref_yr = upd_d.year if upd_d else get_ist_now().year
    raw_open = str(item.get("open_date") or "").strip()
    raw_close = str(item.get("close_date") or "").strip()

    close_d = parse_ipo_date(raw_close, fallback_year=ref_yr)
    open_d = parse_ipo_date(raw_open, fallback_year=(close_d.year if close_d else ref_yr))

    if not close_d:
        comb = raw_open if not is_blank_or_tba(raw_open) else str(item.get("dates") or "").strip()
        if comb:
            clean_r = re.sub(r"(\d{1,2})(?:st|nd|rd|th)\b", r"\1", comb, flags=re.I).replace(",", " ")
            m_same = re.search(r"(\d{1,2})\s*(?:-|–|—|to)\s*(\d{1,2})\s+([a-z]{3,9})(?:\s+(\d{2,4}))?", clean_r, flags=re.I)
            if m_same:
                yr = m_same.group(4) or str(ref_yr)
                open_d = parse_ipo_date(f"{m_same.group(1)} {m_same.group(3)} {yr}", fallback_year=ref_yr)
                close_d = parse_ipo_date(f"{m_same.group(2)} {m_same.group(3)} {yr}", fallback_year=ref_yr)
            else:
                parts = re.split(r"\s*(?:\bto\b|–|—)\s*|\s+-\s+", clean_r, flags=re.I)
                if len(parts) == 2:
                    close_d = parse_ipo_date(parts[1], fallback_year=ref_yr)
                    open_d = parse_ipo_date(parts[0], fallback_year=(close_d.year if close_d else ref_yr))
    return open_d, close_d


def has_confirmed_price_band(item: dict) -> bool:
    pb = str(item.get("price_band") or "").strip()
    if is_blank_or_tba(pb):
        return False
    nums = [float(x.replace(",", "")) for x in re.findall(r"\d+(?:,\d+)*(?:\.\d+)?", pb)]
    return any(0 < n < 200000 for n in nums)


def fetch_ipo_fundamentals_hub() -> list[dict]:
    """Loads verified IPO fundamental scorecards from marketmunafa-web (`data/ipo-fundamentals.json`)."""
    urls = [
        f"{SITE_BASE_URL}/data/ipo-fundamentals.json?_t={int(time.time())}",
        f"https://raw.githubusercontent.com/{WEB_REPO}/{WEB_BRANCH}/data/ipo-fundamentals.json?_t={int(time.time())}",
    ]
    for u in urls:
        try:
            r = requests.get(u, headers=HTTP_HEADERS, timeout=18)
            if r.status_code == 200 and r.content:
                data = r.json()
                hidden = {
                    str(s).strip().lower()
                    for s in (data.get("hidden_slugs") if isinstance(data, dict) else [] or [])
                    if str(s).strip()
                }
                raw_items = data if isinstance(data, list) else (data.get("items") if isinstance(data, dict) else [])
                items = [
                    it for it in (raw_items or [])
                    if isinstance(it, dict) and str(it.get("slug") or "").strip().lower() not in hidden
                ]
                if items:
                    log.info("✅ Loaded %d IPO scorecards from %s", len(items), u.split("?")[0])
                    return items
        except Exception as exc:
            log.warning("Hub JSON load warning (%s): %s", u.split("?")[0], exc)
    return []


# ==============================================================================
# 4. FUNDAMENTAL STANCE CLASSIFIER (POSITIVE vs BALANCED vs NEGATIVE)
# ==============================================================================
def evaluate_ipo_fundamental_stance(item: dict) -> dict:
    """
    Deterministically classifies an IPO's verified scorecard into:
      - 'positive': Strong Fundamentals (e.g. score >= 70% or verdict='strong', or balanced >= 65% with no severe flags)
      - 'balanced': Mixed / Fair Fundamentals (55% - 69%)
      - 'negative': Cautious / Weak / Expensive Fundamentals (< 55% or verdict in ('caution', 'high_risk'))
    Also extracts verified concrete strengths & risk flags directly from the scorecard JSON.
    """
    sc = item.get("scorecard") or {}
    verdict = str(sc.get("verdict_code") or "insufficient_data").strip().lower()
    pct = sc.get("normalized_pct")
    pct_f = float(pct) if isinstance(pct, (int, float)) else None
    val_code = str(sc.get("valuation_code") or "").strip().lower()
    cfo_code = str(sc.get("cfo_status_code") or "").strip().lower()
    de = sc.get("debt_to_equity")
    roe = sc.get("roe_pct")
    pat_m = sc.get("pat_margin_pct")
    rev_g = sc.get("rev_growth_yoy_pct")
    pat_g = sc.get("pat_growth_yoy_pct")
    fresh_pct = sc.get("fresh_issue_pct")
    ofs_pct = sc.get("ofs_pct")
    pe = sc.get("ipo_pe")
    ann_pe = sc.get("annualised_pe")
    peer_pe = sc.get("peer_median_pe")
    pe_vs_peer = sc.get("pe_vs_peer_pct")

    strengths = []
    risks = []

    if pe is not None and peer_pe is not None and pe_vs_peer is not None:
        if pe_vs_peer <= -10:
            strengths.append(f"Attractive valuation: IPO P/E ({pe}x{f' / Ann. {ann_pe}x' if ann_pe else ''}) is {abs(pe_vs_peer):.1f}% below Peer Median ({peer_pe}x).")
        elif pe_vs_peer >= 15:
            risks.append(f"Expensive valuation: IPO P/E ({pe}x) is {pe_vs_peer:.1f}% above Peer Median ({peer_pe}x).")
        else:
            strengths.append(f"Fairly priced near listed peers: IPO P/E {pe}x vs Peer Median {peer_pe}x.")
    elif val_code in ("expensive", "loss_making"):
        risks.append(f"Valuation concern ({val_code.replace('_', ' ')}).")

    if rev_g is not None or pat_g is not None:
        if (rev_g is not None and rev_g >= 10) and (pat_g is None or pat_g >= 10):
            strengths.append(f"Steady earnings momentum: Revenue {rev_g:+.1f}% YoY" + (f" and PAT {pat_g:+.1f}% YoY." if pat_g is not None else "."))
        elif (rev_g is not None and rev_g < 0) or (pat_g is not None and pat_g < 0):
            risks.append(f"Earnings slowdown: Revenue {rev_g if rev_g is not None else '-'}% YoY | PAT {pat_g if pat_g is not None else '-'}% YoY.")

    if roe is not None:
        if roe >= 15:
            strengths.append(f"Healthy capital efficiency with ROE of {roe}%" + (f" and PAT Margin of {pat_m}%." if pat_m is not None else "."))
        elif roe < 10:
            risks.append(f"Modest return ratio: ROE stands at {roe}%.")

    if fresh_pct is not None:
        if fresh_pct >= 80:
            strengths.append(f"Strong growth-capital alignment: {fresh_pct:.0f}% Fresh Issue (OFS {ofs_pct or 0:.0f}%), so proceeds enter the company rather than exiting holders.")
        elif ofs_pct is not None and ofs_pct >= 60:
            risks.append(f"Heavy Offer for Sale (OFS {ofs_pct:.0f}% vs Fresh {fresh_pct:.0f}%): bulk of proceeds go to selling shareholders.")

    if de is not None:
        if de <= 0.4:
            strengths.append(f"Low balance-sheet leverage with Debt/Equity of {de}.")
        elif de <= 0.85:
            risks.append(f"Moderate leverage (Debt/Equity {de}) to monitor post-listing.")
        else:
            risks.append(f"Elevated debt burden with Debt/Equity at {de}.")

    if cfo_code == "positive":
        strengths.append(f"Positive Operating Cash Flow (CFO): {sc.get('cfo_summary') or 'Reported profits backed by operating cash.'}")
    elif cfo_code == "negative":
        risks.append(f"Negative Operating Cash Flow (CFO): {sc.get('cfo_summary') or 'Cash generation lags reported profit.'}")

    if sc.get("pre_ipo_margin_jump_alert"):
        risks.append(f"Pre-IPO Margin Watch: {sc['pre_ipo_margin_jump_alert']}")

    if str(item.get("segment") or "").upper() == "SME":
        risks.append("SME Liquidity & Lot Risk: SME stocks trade in fixed lots with lower post-listing liquidity and higher volatility.")

    # Always include realistic post-listing valuation caveat for strong IPOs too
    if not risks:
        risks.append("Listing-Day Premium Risk: If the stock lists at a steep jump over the upper price band, immediate valuation comfort narrows for fresh post-listing buyers.")

    # Final Stance Determination
    if verdict == "strong" or (pct_f is not None and pct_f >= 72.0):
        stance = "positive"
    elif verdict in ("high_risk", "caution") or (pct_f is not None and pct_f < 56.0):
        stance = "negative"
    elif verdict == "balanced" and (pct_f is not None and pct_f >= 65.0) and cfo_code != "negative" and val_code != "expensive":
        stance = "positive"
    else:
        stance = "balanced"

    return {
        "stance": stance,
        "verdict_code": verdict,
        "score_display": str(sc.get("score_display") or "-"),
        "normalized_pct": pct_f,
        "star_rating": sc.get("star_rating"),
        "strengths": strengths[:5],
        "risks": risks[:5],
    }


# ==============================================================================
# 5. GOOGLE TRENDS & HISTORICAL IPO SEARCH KEYWORD MINER (EN + HI)
# ==============================================================================
UNSAFE_KW_RE = re.compile(r"\b(guaranteed|jackpot|sure\s*shot|multibagger|target\s*price|price\s*target|buy\s*call|sell\s*call)\b", flags=re.I)

HISTORICAL_IPO_SEARCH_PATTERNS_EN = [
    "{co} IPO hold or sell",
    "{co} IPO buy after listing",
    "{co} IPO long term or short term",
    "should I hold {co} IPO after listing",
    "missed {co} IPO allotment should I buy after listing",
    "{co} IPO listing day strategy",
    "{co} IPO fundamental analysis",
]

HISTORICAL_IPO_SEARCH_PATTERNS_HI = [
    "{co} IPO होल्ड करें या बेचें",
    "{co} IPO लिस्टिंग के बाद खरीदें या नहीं",
    "{co} IPO लॉन्ग टर्म के लिए कैसा है",
    "{co} IPO अलॉटमेंट नहीं मिला तो क्या करें",
    "{co} IPO लिस्टिंग डे रणनीति",
]


def _google_suggest(query: str, hl: str = "en") -> list[str]:
    try:
        url = f"https://suggestqueries.google.com/complete/search?client=firefox&gl=in&hl={hl}&q={urllib.parse.quote(query)}"
        r = requests.get(url, headers=HTTP_HEADERS, timeout=6)
        if r.status_code == 200:
            payload = r.json()
            if isinstance(payload, list) and len(payload) > 1 and isinstance(payload[1], list):
                return [str(x).strip() for x in payload[1] if str(x).strip()]
    except Exception:
        pass
    return []


def _fetch_google_trends_india_ipo() -> list[str]:
    out = []
    try:
        r = requests.get("https://trends.google.com/trending/rss?geo=IN", headers=HTTP_HEADERS, timeout=8)
        if r.status_code == 200 and r.content:
            root = ET.fromstring(r.content)
            for it in root.findall(".//item")[:30]:
                t_el = it.find("title")
                if t_el is not None and t_el.text:
                    txt = t_el.text.strip()
                    if re.search(r"\b(ipo|allotment|listing|gmp|share|stock|nifty|sensex)\b", txt, flags=re.I):
                        if not UNSAFE_KW_RE.search(txt):
                            out.append(txt)
    except Exception:
        pass
    return out[:6]


def mine_post_close_ipo_keywords(company_name: str, stance: str) -> dict:
    """
    Combines:
      1) Live Google Suggest for THIS IPO (`<co> ipo hold or sell`, `<co> ipo buy after listing`, etc.)
      2) Live Google Suggest mining of what Indian investors historically search for closed IPOs
         (generic `ipo hold or sell`, `ipo buy after listing`, `ipo listing ke baad kharide ya nahi`)
      3) Live Google Trends India IPO terms.
    Adapts all proven high-volume historical IPO search patterns cleanly to this company!
    """
    short_co = re.sub(r"\b(limited|ltd|private|pvt|india)\b", "", str(company_name or ""), flags=re.I)
    short_co = " ".join(short_co.split()).strip()[:34] or str(company_name or "IPO")

    en_kws, hi_kws = [], []
    seen_en, seen_hi = set(), set()

    def _add(bucket, seen_set, kw):
        k = " ".join(str(kw or "").split()).strip()
        if not k or len(k) < 5 or len(k) > 78 or UNSAFE_KW_RE.search(k):
            return
        kl = k.lower()
        if kl not in seen_set:
            seen_set.add(kl)
            bucket.append(k)

    # 1. Live Google Suggest for this specific IPO
    for q in (f"{short_co} ipo ", f"{short_co} ipo hold", f"{short_co} ipo listing"):
        for s in _google_suggest(q, hl="en")[:4]:
            _add(en_kws, seen_en, s)

    # 2. Live historical IPO search patterns (what investors search after ANY IPO closes)
    hist_en_seeds = [
        "ipo hold or sell after listing",
        "ipo allotment not received buy after listing",
        "ipo long term or listing gain",
    ]
    for q in hist_en_seeds:
        for s in _google_suggest(q, hl="en")[:2]:
            # Adapt generic historical IPO query into company-specific search intent
            adapted = re.sub(r"^ipo\b", f"{short_co} IPO", s, flags=re.I)
            if short_co.lower() not in adapted.lower():
                adapted = f"{short_co} {s}"
            _add(en_kws, seen_en, adapted)

    for tpl in HISTORICAL_IPO_SEARCH_PATTERNS_EN:
        if stance == "negative" and "long term" in tpl and len(en_kws) < 10:
            _add(en_kws, seen_en, f"why avoid {short_co} IPO for long term")
        _add(en_kws, seen_en, tpl.format(co=short_co))

    # 3. Hindi live suggest + proven historical Hindi IPO queries
    for q in (f"{short_co} ipo ", "ipo hold kare ya beche", "ipo listing ke baad kharide ya nahi"):
        for s in _google_suggest(q, hl="hi")[:3]:
            adapted = re.sub(r"^ipo\b", f"{short_co} IPO", s, flags=re.I)
            if short_co.lower() not in adapted.lower():
                adapted = f"{short_co} {s}"
            _add(hi_kws, seen_hi, adapted)

    for tpl in HISTORICAL_IPO_SEARCH_PATTERNS_HI:
        _add(hi_kws, seen_hi, tpl.format(co=short_co))
    if stance == "negative":
        _add(hi_kws, seen_hi, f"{short_co} IPO लॉन्ग टर्म के लिए क्यों जोखिम भरा है")

    trends_in = _fetch_google_trends_india_ipo()
    return {
        "short_company": short_co,
        "en": en_kws[:8],
        "hi": hi_kws[:8],
        "trends_india": trends_in,
    }


# ==============================================================================
# 6. GEMINI CLIENT & HUMAN-WRITTEN ARTICLE GENERATOR (EN + HI INDEPENDENT)
# ==============================================================================
def get_gemini_keys() -> list[str]:
    raw = " ".join([
        os.getenv("GEMINI_API_KEY_1", ""),
        os.getenv("GEMINI_API_KEY_2", ""),
        os.getenv("GEMINI_API_KEY", ""),
        os.getenv("GEMINI_API_KEYS", ""),
    ])
    keys = []
    for k in re.split(r"[\s,;]+", raw):
        kc = k.strip('"\' ')
        if len(kc) > 10 and kc not in keys:
            keys.append(kc)
    if not keys:
        raise ValueError("No GEMINI_API_KEY found in environment.")
    return keys


def parse_json_safely(raw_text: str):
    if not raw_text:
        return None
    s = re.sub(r"^```json\s*|\s*```$", "", str(raw_text).strip(), flags=re.I).strip()
    m = re.search(r"\{.*\}", s, flags=re.S)
    cand = m.group(0) if m else s
    for strict_m in (True, False):
        try:
            return json.loads(cand, strict=strict_m)
        except Exception:
            pass
    try:
        return json.loads(re.sub(r",\s*([}\]])", r"\1", cand), strict=False)
    except Exception:
        return None


def call_gemini_json(prompt: str, temperature: float = 0.36, label: str = "JSON") -> dict:
    keys = get_gemini_keys()
    models = list(dict.fromkeys([ACTIVE_MODEL, FALLBACK_MODEL]))
    last_err = None
    for attempt in range(1, 4):
        for model_name in models:
            for key in keys:
                try:
                    client = genai.Client(api_key=key)
                    resp = client.models.generate_content(
                        model=model_name,
                        contents=prompt,
                        config=types.GenerateContentConfig(
                            response_mime_type="application/json",
                            temperature=temperature,
                        ),
                    )
                    parsed = parse_json_safely((resp.text or "").strip())
                    if isinstance(parsed, dict):
                        return parsed
                except Exception as exc:
                    last_err = exc
                    time.sleep(1.5 * attempt)
        log.warning("Retry %d/3 for [%s]...", attempt, label)
    raise RuntimeError(f"[{label}] Gemini JSON failed: {last_err}")


BANNED_PHRASES = [
    "delve into", "tapestry", "in conclusion", "in summary", "game-changer", "testament to",
    "moreover,", "furthermore,", "additionally,", "notably,", "crucially,", "in this article",
    "let's explore", "guaranteed profit", "multibagger", "sure shot", "target price", "price target",
    "stop loss", "buy now", "sell now", "strong buy", "ai-generated", "automated bot", "chatgpt",
    "इसके अलावा,", "इसके अतिरिक्त,", "गौरतलब है कि", "निष्कर्ष के तौर पर", "कुल मिलाकर,",
    "इस लेख में", "आइए जानते हैं", "टारगेट प्राइस", "शेयर भागेगा", "मल्टीबैगर", "खरीदारी करें",
]


def clean_prose(obj, lc="en"):
    if isinstance(obj, str):
        s = re.sub(r"\*\*([^*]+)\*\*", r"\1", obj)
        s = re.sub(r"\b(?:Rs\.?|INR)\s*(?=\d)", "₹", s, flags=re.I)
        if lc == "hi":
            s = re.sub(r"(\d[\d,.]*)\s*(?:Cr\.?|crores?)\b", r"\1 करोड़", s, flags=re.I)
            s = s.replace("त्रैमासिक", "तिमाही")
        if s.count("—") > 1:
            parts = s.split("—")
            s = parts[0] + "—" + " - ".join(parts[1:])
        return s.strip()
    if isinstance(obj, list):
        return [clean_prose(x, lc) for x in obj]
    if isinstance(obj, dict):
        return {k: clean_prose(v, lc) for k, v in obj.items()}
    return obj


def validate_post_close_article(draft: dict, lc: str) -> list[str]:
    errs = []
    title = str(draft.get("seo_title") or "").strip()
    meta = str(draft.get("meta_description") or "").strip()
    intro = str(draft.get("intro_paragraph") or "").strip()
    sections = [s for s in (draft.get("sections") or []) if isinstance(s, dict) and s.get("heading") and s.get("body")]
    faqs = [f for f in (draft.get("faqs") or []) if isinstance(f, dict) and f.get("q") and f.get("a")]

    max_t = 82 if lc == "en" else 96
    if len(title) < 32 or len(title) > max_t:
        errs.append(f"seo_title length ({len(title)}) must be 36-{max_t} chars.")
    if len(meta) < 95 or len(meta) > 158:
        errs.append(f"meta_description length ({len(meta)}) must be 102-152 chars.")
    if len(intro) < 45:
        errs.append("intro_paragraph is too short.")
    if len(sections) < 4:
        errs.append("Write 4 to 5 focused question-led sections covering Hold vs Sell, Long-Term Case, Post-Listing Buying (for unallotted investors), and Risks.")
    q_cnt = sum(1 for s in sections if "?" in str(s.get("heading") or ""))
    if q_cnt < 3:
        errs.append(f"At least 3 section headings must be natural human investor questions ending with '?' (got {q_cnt}).")
    if len(faqs) < 4:
        errs.append("Include 4 real post-close investor FAQs.")

    blob = " ".join(
        [title, meta, intro, str(draft.get("bottom_line") or "")]
        + [str(x) for x in (draft.get("key_highlights") or [])]
        + [f"{s.get('heading','')} {s.get('body','')}" for s in sections]
        + [f"{f.get('q','')} {f.get('a','')}" for f in faqs]
    )
    hits = [p for p in BANNED_PHRASES if p in blob.lower()]
    if hits:
        errs.append(f"Banned AI/SEBI phrases found: {hits[:4]}")
    if lc == "hi":
        hi_chars = len(re.findall(r"[\u0900-\u097F]", blob))
        if hi_chars < 450:
            errs.append(f"Too few Hindi Devanagari chars ({hi_chars}). Write naturally in full Hindi.")
        if re.search(r"\d\s+Cr\b", blob):
            errs.append("Use 'करोड़' instead of English 'Cr' in Hindi text.")
    return errs


def generate_post_close_lang(item: dict, eval_info: dict, kw_pack: dict, lc: str, date_display: str, en_title_ref: str = "") -> dict:
    short_co = kw_pack["short_company"]
    stance = eval_info["stance"]
    sc = item.get("scorecard") or {}

    # Build grounded fact sheet strictly from `data/ipo-fundamentals.json`
    fact_sheet = {
        "company": item.get("company"),
        "short_company": short_co,
        "segment": item.get("segment", "Mainboard"),
        "price_band": item.get("price_band", "-"),
        "open_date": item.get("open_date", "-"),
        "close_date": item.get("close_date", "-"),
        "lot_size": item.get("lot_size", 0),
        "issue_size": item.get("issue_size", "-"),
        "fundamental_stance": stance.upper(),
        "verdict_code": eval_info["verdict_code"],
        "total_score": eval_info["score_display"],
        "score_pct": eval_info["normalized_pct"],
        "star_rating": eval_info["star_rating"],
        "ipo_pe": sc.get("ipo_pe"),
        "annualised_pe": sc.get("annualised_pe"),
        "annualised_period": sc.get("annualised_period"),
        "peer_median_pe": sc.get("peer_median_pe"),
        "pe_vs_peer_pct": sc.get("pe_vs_peer_pct"),
        "roe_pct": sc.get("roe_pct"),
        "pat_margin_pct": sc.get("pat_margin_pct"),
        "rev_growth_yoy_pct": sc.get("rev_growth_yoy_pct"),
        "pat_growth_yoy_pct": sc.get("pat_growth_yoy_pct"),
        "debt_to_equity": sc.get("debt_to_equity"),
        "fresh_issue_pct": sc.get("fresh_issue_pct"),
        "ofs_pct": sc.get("ofs_pct"),
        "cfo_summary": sc.get("cfo_summary"),
        "pre_ipo_margin_jump_alert": sc.get("pre_ipo_margin_jump_alert"),
        "scorecard_rows": sc.get("rows") or [],
        "listed_peers": sc.get("listed_peers") or [],
        "verified_strengths": eval_info["strengths"],
        "verified_risks": eval_info["risks"],
    }

    if stance == "positive":
        angle_guide = (
            "STANCE = POSITIVE / STRONG FUNDAMENTALS:\n"
            f"- Headline Hook: Ask a sharp, curiosity-driven human question inspired by what retail investors think right after close — e.g., "
            f"EN: 'Could Selling {short_co} IPO Early Be a Mistake? Hold vs Buy After Listing Check' | "
            f"HI: 'क्या {short_co} IPO को जल्दी बेचना गलती होगी? लॉन्ग टर्म होल्ड और लिस्टिंग के बाद खरीदारी का पूरा गणित'\n"
            "- Cover BOTH audiences thoroughly:\n"
            "  1) ALLOTTED INVESTORS: Why selling immediately on listing day could mean exiting a fundamentally strong business early — explain exact valuation discount vs peers, 100% Fresh Issue, ROE, consistent profits, and positive CFO.\n"
            "  2) UNALLOTTED INVESTORS (Missed Allotment): If you don't get allotment, does buying after listing make sense? Explain clearly how to judge post-listing entry using the IPO P/E vs Peer Median P/E (e.g., reasonable entry if listing pop stays modest vs waiting for dips if listing opens at a huge premium).\n"
            "  3) HONEST BALANCE: Still clearly highlight the real risks (debt/equity, sector risks, listing-day valuation surge)."
        )
    elif stance == "negative":
        angle_guide = (
            "STANCE = NEGATIVE / CAUTIOUS FUNDAMENTALS:\n"
            f"- Headline Hook: Ask a direct, protective human question — e.g., "
            f"EN: 'Why Holding {short_co} IPO for the Long Term Carries Key Fundamental Risks' | "
            f"HI: '{short_co} IPO के शेयर लंबे समय तक क्यों नहीं रखने चाहिए? अलॉटमेंट के बाद की असली तस्वीर'\n"
            "- Cover BOTH audiences honestly:\n"
            "  1) ALLOTTED INVESTORS: Why holding blindly for the long term can be risky based strictly on verified red flags (expensive P/E vs peers, high OFS %, weak/negative CFO, elevated debt, or margin spikes).\n"
            "  2) UNALLOTTED INVESTORS (Missed Allotment): Should you buy right after listing? Explain plainly why chasing on listing day carries elevated downside risk until quarterly post-listing results prove earnings durability.\n"
            "  3) FAIRNESS: Briefly mention any verified positive pillars so the analysis stays balanced and objective."
        )
    else:
        angle_guide = (
            "STANCE = BALANCED / MIXED FUNDAMENTALS:\n"
            f"- Headline Hook: Ask a crisp balanced investor question — e.g., "
            f"EN: '{short_co} IPO Closed: Book Listing Gains, Hold Long Term, or Buy After Listing?' | "
            f"HI: '{short_co} IPO बंद: लिस्टिंग गेन बुक करें, लॉन्ग टर्म रखें या लिस्टिंग के बाद खरीदें?'\n"
            "- Weigh verified positives against valuation/debt/cash-flow limits clearly for BOTH allotted and unallotted investors."
        )

    if lc == "en":
        lang_voice = (
            "ENGLISH VOICE (Senior Mint / Economic Times Mumbai Desk Reporter):\n"
            "- Sharp, plain, human Indian financial journalism. NO robotic AI phrases. NO buy/sell/target tips.\n"
            "- Target 520-680 words across intro + 5 crisp question-led sections.\n"
            "- `url_slug`: Short 4-6 word English focus slug (NO date/year), e.g., "
            f"`{re.sub(r'[^a-z0-9]+', '-', short_co.lower()).strip('-')}-ipo-hold-or-sell-post-listing`."
        )
        target_kws = kw_pack["en"]
    else:
        lang_voice = (
            "HINDI VOICE (Independent Dainik Bhaskar / Moneycontrol Hindi Reporter — NOT a translation of English!):\n"
            f"- English headline was: \"{en_title_ref}\" — craft a genuinely fresh, engaging Hindi headline & flow!\n"
            "- Use natural everyday Hindi ('करोड़', 'लाख', 'मुनाफा', 'कर्ज', 'लिस्टिंग के बाद खरीदें या नहीं', 'होल्ड करें या बेचें'). NEVER leak English 'Cr' inside Hindi sentences.\n"
            "- Target 520-680 words across intro + 5 crisp question-led sections.\n"
            "- `url_slug`: Distinct 4-6 word HINDI-SEARCH Romanized ASCII slug (NO date/year), e.g., "
            f"`{re.sub(r'[^a-z0-9]+', '-', short_co.lower()).strip('-')}-ipo-hold-kare-ya-beche`."
        )
        target_kws = kw_pack["hi"]

    prompt = f"""
You are Sachin Patel, financial editor of Market Munafa, writing an IPO Closing-Day Fundamental Strategy Guide for {item.get('company')} on {date_display} in {LANG_UI[lc]['name']}.

{angle_guide}

{lang_voice}

HIGH-INTENT GOOGLE TRENDS & HISTORICAL IPO SEARCH KEYWORDS TO ANSWER NATURALLY (ZERO STUFFING):
{", ".join(target_kws)}

STRICT SEBI-SAFE & 200/200 NUMERIC INTEGRITY RULES:
1. Use ONLY the exact verified numbers present in VERIFIED SCORECARD DATA below. NEVER invent subscription figures, GMP numbers, target prices, or listing-day price predictions.
2. Frame every decision around **fundamental data & risk-reward** (educational analysis) — NEVER tell the reader "Buy now", "Sell immediately", or promise guaranteed returns. Let the verified numbers (P/E vs Peers, ROE, Debt/Equity, Fresh vs OFS, CFO) speak clearly.
3. Make AT LEAST 4 of the 5 section headings natural human investor QUESTIONS ending with `?`, directly matching what allotted & unallotted investors search on Google after an IPO closes:
   - Section 1: Hold vs Sell / Could Selling Early Be a Mistake? (or Why Long-Term Holding Carries Risk if negative)
   - Section 2: What Do the Verified Fundamentals & Valuation Numbers Actually Show?
   - Section 3: Why Investors Consider (or Avoid) {short_co} IPO for the Long Term?
   - Section 4: Missed Allotment? Should You Buy {short_co} Shares After Listing?
   - Section 5: Which Key Risks Must You Watch Before Taking Any Call on Listing Day?
4. Write 4 sharp company-specific FAQs answering the exact questions investors type on Google after IPO close.
5. Also generate `cf_image_prompt` (ONLY needed when lc == 'en'): a 30-45 word photorealistic English visual scene prompt for Cloudflare Workers AI representing {short_co}'s industry/sector and market mood (16:9 editorial financial photography, crisp natural lighting, STRICTLY ZERO text, ZERO letters, ZERO numbers, ZERO watermarks).

VERIFIED SCORECARD DATA (GROUND TRUTH — DO NOT ALTER NUMBERS):
{json.dumps(fact_sheet, ensure_ascii=False, indent=2)}

Return ONLY valid JSON:
{{
  "seo_title": "Punchy human headline (38-78 chars EN / 40-90 chars HI)",
  "url_slug": "short-clean-ascii-slug-no-date",
  "meta_description": "Complete 108-150 char newsroom standfirst naming {short_co}, score/P/E, and Hold vs Buy-After-Listing angle",
  "cf_image_prompt": "Photorealistic 16:9 editorial business photography scene matching {short_co}'s sector, zero text/letters/watermarks",
  "intro_paragraph": "Crisp 3-sentence opening straight on the IPO closing & core fundamental verdict",
  "key_highlights": ["Verified takeaway 1", "Verified takeaway 2", "Verified takeaway 3", "Verified takeaway 4"],
  "sections": [
    {{"heading": "Natural human question heading ending with ?", "body": "2 short paragraphs (90-130 words) separated by \\n\\n"}},
    {{"heading": "Natural human question heading ending with ?", "body": "2 short paragraphs (90-130 words) separated by \\n\\n"}},
    {{"heading": "Natural human question heading ending with ?", "body": "2 short paragraphs (90-130 words) separated by \\n\\n"}},
    {{"heading": "Natural human question heading ending with ?", "body": "2 short paragraphs (90-130 words) separated by \\n\\n"}},
    {{"heading": "Natural human question heading ending with ?", "body": "2 short paragraphs (80-115 words) separated by \\n\\n"}}
  ],
  "pros_bullets": ["Verified fundamental strength 1", "Verified fundamental strength 2", "Verified fundamental strength 3"],
  "cons_bullets": ["Verified risk/caution 1", "Verified risk/caution 2", "Verified risk/caution 3"],
  "bottom_line": "Balanced 2-3 sentence educational conclusion for both allotted & unallotted investors",
  "faqs": [
    {{"q": "Question 1 starting with {short_co} IPO?", "a": "Direct 1-2 sentence verified answer"}},
    {{"q": "Question 2 about buying after listing if allotment not received?", "a": "Direct 1-2 sentence verified answer"}},
    {{"q": "Question 3 about long-term holding / risks?", "a": "Direct 1-2 sentence verified answer"}},
    {{"q": "Question 4 about valuation P/E vs peers?", "a": "Direct 1-2 sentence verified answer"}}
  ]
}}
"""
    draft = clean_prose(call_gemini_json(prompt, temperature=0.38, label=f"POST-CLOSE-{lc.upper()}"), lc)
    for rnd in range(1, 3):
        errs = validate_post_close_article(draft, lc)
        if not errs:
            return draft
        log.info("🔧 [%s] Polish round %d/2: %s", lc.upper(), rnd, errs[:2])
        err_lines = "\n- ".join(errs)
        fix_prompt = f"""
Fix EVERY issue below in this {LANG_UI[lc]['name']} post-close IPO JSON while keeping 100% of verified scorecard numbers exact and strictly SEBI-safe:
ISSUES:
- {err_lines}

CURRENT JSON:
{json.dumps(draft, ensure_ascii=False)}

Return ONLY the fixed valid JSON.
"""
        try:
            fixed = clean_prose(call_gemini_json(fix_prompt, temperature=0.18, label=f"FIX-{lc.upper()}"), lc)
            if isinstance(fixed, dict) and fixed.get("sections"):
                draft = fixed
        except Exception:
            break
    return draft


# ==============================================================================
# 7. CLOUDFLARE WORKERS AI THUMBNAIL GENERATOR (1280x720)
# ==============================================================================
def _load_pil_font(size: int, bold: bool = True):
    if ImageFont is None:
        return None
    candidates = (
        [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
            "/usr/share/fonts/truetype/freefont/FreeSansBold.ttf",
        ]
        if bold
        else [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        ]
    )
    for fp in candidates:
        if os.path.exists(fp):
            try:
                return ImageFont.truetype(fp, size)
            except Exception:
                pass
    return ImageFont.load_default()


def _call_cloudflare_ai_image(prompt_text: str, seed: int) -> bytes | None:
    """
    Generates a photorealistic 1280x720 base image using Cloudflare Workers AI:
      1) Primary: User's Cloudflare Thumb Worker (`CF_THUMB_WORKER_URL`, e.g. mm-thumb-ai.*.workers.dev)
      2) Backup: Direct Cloudflare REST API (`CF_ACCOUNT_ID` + `CF_API_TOKEN`)
    """
    # 1. Custom Cloudflare Worker endpoint (matches admin.html)
    if CF_THUMB_WORKER_URL:
        hdrs = {"Content-Type": "application/json", "User-Agent": HTTP_HEADERS["User-Agent"]}
        if CF_THUMB_SECRET:
            hdrs["X-Admin-Secret"] = CF_THUMB_SECRET
        try:
            r = requests.post(
                CF_THUMB_WORKER_URL,
                headers=hdrs,
                json={"prompt": prompt_text, "width": 1280, "height": 720, "steps": 6, "seed": seed},
                timeout=45,
            )
            if r.status_code == 200 and r.content:
                ct = (r.headers.get("Content-Type") or "").lower()
                if "application/json" in ct:
                    j = r.json() or {}
                    b64 = j.get("image") or (j.get("result") or {}).get("image") or ""
                    if b64:
                        if "," in b64 and b64.startswith("data:"):
                            b64 = b64.split(",", 1)[1]
                        raw = base64.b64decode(b64)
                        if len(raw) > 2000:
                            log.info("☁️ Cloudflare AI Thumb Worker generated %d KB image.", len(raw) // 1024)
                            return raw
                elif len(r.content) > 2000:
                    log.info("☁️ Cloudflare AI Thumb Worker returned %d KB binary image.", len(r.content) // 1024)
                    return r.content
            else:
                log.warning("Cloudflare Thumb Worker HTTP %s: %s", r.status_code, r.text[:140])
        except Exception as exc:
            log.warning("Cloudflare Thumb Worker warning: %s", exc)

    # 2. Direct Cloudflare Workers AI REST API fallback (if CF_ACCOUNT_ID & CF_API_TOKEN set)
    if CF_ACCOUNT_ID and CF_API_TOKEN:
        ep = f"https://api.cloudflare.com/client/v4/accounts/{CF_ACCOUNT_ID}/ai/run/{CF_IMAGE_MODEL}"
        try:
            r = requests.post(
                ep,
                headers={"Authorization": f"Bearer {CF_API_TOKEN}", "Content-Type": "application/json"},
                json={"prompt": prompt_text, "steps": 6},
                timeout=45,
            )
            if r.status_code == 200 and r.content:
                ct = (r.headers.get("Content-Type") or "").lower()
                if "application/json" in ct:
                    j = r.json() or {}
                    b64 = (j.get("result") or {}).get("image") or ""
                    if b64:
                        raw = base64.b64decode(b64)
                        if len(raw) > 2000:
                            log.info("☁️ Direct Cloudflare AI REST API generated %d KB image.", len(raw) // 1024)
                            return raw
                elif len(r.content) > 2000:
                    log.info("☁️ Direct Cloudflare AI REST API returned %d KB image.", len(r.content) // 1024)
                    return r.content
        except Exception as exc:
            log.warning("Direct Cloudflare AI REST warning: %s", exc)
    return None


def create_cf_post_close_thumbnail(item: dict, eval_info: dict, cf_prompt: str, slug_id: str) -> str:
    """
    Produces a sharp 1280x720 JPEG thumbnail powered by Cloudflare Workers AI + clean editorial overlay.
    Falls back cleanly to a high-contrast dark navy editorial card if Cloudflare is temporarily offline.
    """
    out_path = os.path.join(THUMB_DIR, f"ipo_close_{slug_id}.jpg")
    company = str(item.get("company") or "IPO Update").strip()
    short_co = re.sub(r"\b(limited|ltd|private|pvt)\b", "", company, flags=re.I).strip()[:32]
    stance = eval_info["stance"]
    score_disp = eval_info["score_display"]
    pct = eval_info["normalized_pct"]
    pb = str(item.get("price_band") or "").strip()

    prompt_final = (
        f"{cf_prompt.strip()}, photorealistic Indian corporate and stock market editorial photography, "
        f"sharp natural lighting, 16:9 widescreen, strictly no text, no words, no letters, no watermark"
        if cf_prompt and len(cf_prompt.strip()) > 20
        else f"Modern Indian industrial and corporate headquarters representing {short_co}, golden hour editorial financial photography, 16:9 widescreen, strictly no text, no letters, no watermark"
    )
    seed = int(hashlib.md5(f"{slug_id}|{company}".encode()).hexdigest()[:6], 16)
    cf_bytes = _call_cloudflare_ai_image(prompt_final, seed=seed)

    if Image is None:
        if cf_bytes:
            with open(out_path, "wb") as f:
                f.write(cf_bytes)
            return out_path
        return ""

    W, H = 1280, 720
    if cf_bytes:
        try:
            im = Image.open(io.BytesIO(cf_bytes)).convert("RGB")
            iw, ih = im.size
            scale = max(W / iw, H / ih)
            nw, nh = int(iw * scale), int(ih * scale)
            im = im.resize((nw, nh), Image.Resampling.LANCZOS)
            left = max(0, (nw - W) // 2)
            top = max(0, int((nh - H) * 0.45))
            im = im.crop((left, top, left + W, top + H))
        except Exception:
            im = Image.new("RGB", (W, H), (12, 24, 44))
    else:
        im = Image.new("RGB", (W, H), (12, 24, 44))
        draw_bg = ImageDraw.Draw(im)
        for x in range(0, W, 80):
            draw_bg.line([(x, 0), (x, H)], fill=(22, 38, 64), width=1)
        for y in range(0, H, 80):
            draw_bg.line([(0, y), (W, y)], fill=(22, 38, 64), width=1)

    if not CF_THUMB_PURE_PHOTO:
        # Bottom editorial gradient overlay for crisp mobile readability
        overlay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        odraw = ImageDraw.Draw(overlay)
        for y in range(H - 260, H):
            alpha = int(225 * ((y - (H - 260)) / 260.0))
            odraw.line([(0, y), (W, y)], fill=(8, 15, 28, alpha))

        badge_col = (4, 120, 87, 242) if stance == "positive" else ((185, 28, 28, 242) if stance == "negative" else (29, 78, 216, 242))
        accent_bar = (16, 185, 129, 255) if stance == "positive" else ((239, 68, 68, 255) if stance == "negative" else (59, 130, 246, 255))
        badge_txt = (
            "IPO CLOSED | HOLD OR BUY AFTER LISTING?"
            if stance == "positive"
            else ("IPO CLOSED | LONG-TERM RISK CHECK" if stance == "negative" else "IPO CLOSED | HOLD OR BOOK PROFIT?")
        )

        f_badge = _load_pil_font(22, bold=True)
        f_title = _load_pil_font(44, bold=True)
        f_sub = _load_pil_font(24, bold=False)
        f_brand = _load_pil_font(20, bold=True)

        tb = odraw.textbbox((0, 0), badge_txt, font=f_badge)
        bw = (tb[2] - tb[0]) + 36
        odraw.rounded_rectangle([42, 34, 42 + bw, 80], radius=8, fill=badge_col)
        odraw.text((60, 44), badge_txt, font=f_badge, fill=(255, 255, 255, 255))

        # Left accent bar + Company Headline + Verified Score Subtitle
        odraw.rectangle([42, H - 146, 51, H - 46], fill=accent_bar)
        main_lbl = f"{short_co.upper()} IPO"[:32]
        odraw.text((68, H - 144), main_lbl, font=f_title, fill=(255, 255, 255, 255))

        sub_parts = []
        if score_disp and score_disp != "-":
            sub_parts.append(f"Score: {score_disp}" + (f" ({int(round(pct))}%)" if pct is not None else ""))
        if pb and not is_blank_or_tba(pb):
            sub_parts.append(f"Band: {pb.replace('₹', 'Rs.')}")
        sub_parts.append(str(item.get("segment") or "Mainboard").upper())
        sub_line = "  |  ".join(sub_parts)[:72]
        odraw.text((68, H - 84), sub_line, font=f_sub, fill=(226, 232, 240, 255))

        br_txt = "MARKET MUNAFA"
        bb = odraw.textbbox((0, 0), br_txt, font=f_brand)
        brw = (bb[2] - bb[0]) + 30
        odraw.rounded_rectangle([W - brw - 38, H - 84, W - 38, H - 44], radius=7, fill=(11, 22, 44, 235))
        odraw.text((W - brw - 23, H - 74), br_txt, font=f_brand, fill=(250, 204, 21, 255))

        im = Image.alpha_composite(im.convert("RGBA"), overlay).convert("RGB")

    im.save(out_path, format="JPEG", quality=92, optimize=True)
    return out_path


# ==============================================================================
# 8. ARTICLE HTML BUILDER (SCORECARD + PEERS + Q&A + FAQs + CLEAN TRANSLATOR)
# ==============================================================================
def build_post_close_html(
    lc: str,
    draft: dict,
    item: dict,
    eval_info: dict,
    kw_pack: dict,
    now_ist: datetime,
    uid_short: str,
    related_posts: list[dict],
) -> str:
    ui = LANG_UI[lc]
    sc = item.get("scorecard") or {}
    stance = eval_info["stance"]
    now_iso = now_ist.isoformat(timespec="seconds")
    ist_disp = now_ist.strftime("%B %d, %Y, %I:%M %p IST")
    title = str(draft["seo_title"]).strip()
    desc = str(draft.get("meta_description") or title).strip()[:155]
    intro = str(draft["intro_paragraph"]).strip()
    highlights = [str(x).strip() for x in (draft.get("key_highlights") or []) if str(x).strip()][:4]
    sections = [s for s in (draft.get("sections") or []) if isinstance(s, dict) and s.get("heading") and s.get("body")]
    pros = [str(x).strip() for x in (draft.get("pros_bullets") or []) if str(x).strip()][:4]
    cons = [str(x).strip() for x in (draft.get("cons_bullets") or []) if str(x).strip()][:4]
    bottom_line = str(draft.get("bottom_line") or "").strip()
    faqs = [f for f in (draft.get("faqs") or []) if isinstance(f, dict) and f.get("q") and f.get("a")][:4]
    hero_ph = "__MM_THUMB_URL__"

    accent_col = "#047857" if stance == "positive" else ("#b91c1c" if stance == "negative" else "#1d4ed8")
    kicker_txt = ui["kicker_pos"] if stance == "positive" else (ui["kicker_neg"] if stance == "negative" else ui["kicker_bal"])

    news_schema = json.dumps({
        "@context": "https://schema.org",
        "@type": "NewsArticle",
        "headline": title[:110],
        "description": desc[:160],
        "keywords": ", ".join((kw_pack.get(lc) or [])[:6]),
        "articleSection": "IPO",
        "inLanguage": ui["in_lang"],
        "isAccessibleForFree": True,
        "about": [{"@type": "Organization", "name": item.get("company", "")}],
        "mainEntityOfPage": {"@type": "WebPage", "@id": f"__MM_URL_{lc.upper()}__"},
        "image": [
            {"@type": "ImageObject", "url": hero_ph, "width": 1280, "height": 720, "representativeOfPage": True},
            hero_ph,
        ],
        "datePublished": now_iso,
        "dateModified": now_iso,
        "author": {"@type": "Person", "name": AUTHOR_NAME, "url": f"{SITE_BASE_URL}/about"},
        "publisher": {"@type": "Organization", "name": "Market Munafa", "url": SITE_BASE_URL, "logo": {"@type": "ImageObject", "url": SITE_LOGO_URL}},
    }, ensure_ascii=False)

    faq_entities = [
        {
            "@type": "Question",
            "name": re.sub(r"^(?:Q|प्र|પ્ર)\s*[:：]\s*", "", str(f["q"]).strip(), flags=re.I),
            "acceptedAnswer": {"@type": "Answer", "text": str(f["a"]).strip()},
        }
        for f in faqs
    ]
    faq_schema_tag = (
        f'<script type="application/ld+json">{json.dumps({"@context": "https://schema.org", "@type": "FAQPage", "mainEntity": faq_entities}, ensure_ascii=False)}</script>'
        if faq_entities else ""
    )

    gt_css, langbar_html, gt_script = build_mm_translator_css_and_bar(lc, ACTIVE_LANGS)

    # 1. Highlights box
    hl_html = ""
    if highlights:
        hl_li = "".join(f"<li style='margin-bottom:7px;'>{html.escape(h)}</li>" for h in highlights)
        hl_html = f"""
  <div class="mm-pc-box" style="background:#f8fafc; border:1px solid #e2e8f0; border-left:4px solid {accent_col}; border-radius:10px; padding:15px 18px; margin:18px 0 22px 0;">
    <div style="font-size:16px; font-weight:800; color:#0f172a; margin-bottom:9px;">{html.escape(ui['highlights_title'])}</div>
    <ul style="margin:0; padding-left:20px; font-size:15px; color:#1e293b; line-height:1.72;">{hl_li}</ul>
  </div>"""

    # 2. Verified Fundamental Scorecard Table (exact numbers from ipo-fundamentals.json)
    sc_rows_html = []
    for r in (sc.get("rows") or []):
        if not isinstance(r, dict):
            continue
        k = str(r.get("key") or "")
        lbl = ui["row_lbls"].get(k) or r.get("label") or k
        metric = str(r.get("metric") or "TBA")
        reading = str(r.get("reading") or "")
        sc_str = f"{r.get('score')} / {r.get('max')}" if (r.get("score") is not None and r.get("max") is not None) else "—"
        sc_rows_html.append(
            f"<tr><td><strong>{html.escape(lbl)}</strong></td><td><strong>{html.escape(metric)}</strong></td><td>{html.escape(reading)}</td><td style='text-align:center;font-weight:800;'>{html.escape(sc_str)}</td></tr>"
        )
    pct_lbl = f"{int(round(eval_info['normalized_pct']))}%" if eval_info["normalized_pct"] is not None else ""
    tot_disp = eval_info["score_display"] + (f" ({pct_lbl})" if pct_lbl else "")
    star_disp = f" ★ {float(eval_info['star_rating']):.1f}/5" if eval_info.get("star_rating") else ""
    scorecard_html = ""
    if sc_rows_html:
        scorecard_html = f"""
  <h2 style="color:#0f172a; font-size:20px; margin:24px 0 10px 0; border-left:4px solid {accent_col}; padding-left:10px;">{html.escape(ui['scorecard_title'])}</h2>
  <div class="mm-table-wrap">
    <table>
      <thead>
        <tr>
          <th>{html.escape(ui['th_param'])}</th>
          <th>{html.escape(ui['th_fig'])}</th>
          <th>{html.escape(ui['th_read'])}</th>
          <th style="text-align:center;">{html.escape(ui['th_score'])}</th>
        </tr>
      </thead>
      <tbody>
        {"".join(sc_rows_html)}
        <tr class="mm-tot-row" style="background:#f1f5f9;">
          <td colspan="2"><strong>{html.escape(ui['total_lbl'])}</strong></td>
          <td><strong>{html.escape(str(item.get('price_band') or '-'))} • {html.escape(str(item.get('open_date') or ''))} – {html.escape(str(item.get('close_date') or ''))}</strong></td>
          <td style="text-align:center;font-weight:900;color:{accent_col};">{html.escape(tot_disp + star_disp)}</td>
        </tr>
      </tbody>
    </table>
  </div>"""

    # 3. Peer Table (if available)
    peer_html = ""
    peers = sc.get("listed_peers") or []
    if peers:
        p_rows = "".join(
            f"<tr><td><strong>{html.escape(str(p.get('name') or '-'))}</strong></td>"
            f"<td>{html.escape(str(p['pe']) + 'x') if p.get('pe') is not None else '—'}</td>"
            f"<td>{html.escape(str(p['roe']) + '%') if p.get('roe') is not None else '—'}</td>"
            f"<td>{html.escape(str(p.get('revenue') or '—'))}</td></tr>"
            for p in peers if isinstance(p, dict)
        )
        peer_html = f"""
  <h2 style="color:#0f172a; font-size:19px; margin:22px 0 10px 0; border-left:4px solid #1d4ed8; padding-left:10px;">{html.escape(ui['peer_title'])}</h2>
  <div class="mm-table-wrap">
    <table>
      <thead><tr><th>{html.escape(ui['peer_cols'][0])}</th><th>{html.escape(ui['peer_cols'][1])}</th><th>{html.escape(ui['peer_cols'][2])}</th><th>{html.escape(ui['peer_cols'][3])}</th></tr></thead>
      <tbody>{p_rows}</tbody>
    </table>
  </div>"""

    # 4. Main Question-Led Sections
    sec_parts = []
    for s in sections:
        paras = [p.strip() for p in re.split(r"\n\s*\n|\n", str(s["body"]).strip()) if p.strip()]
        p_html = "".join(f'<p style="font-size:15.5px; color:#1e293b; line-height:1.82; margin:0 0 14px 0;">{html.escape(p)}</p>' for p in paras)
        sec_parts.append(
            f'<h2 style="color:#0f172a; font-size:20px; margin:24px 0 10px 0; border-left:4px solid {accent_col}; padding-left:11px; line-height:1.38;">{html.escape(str(s["heading"]).strip())}</h2>\n{p_html}'
        )
    sections_html = "\n".join(sec_parts)

    # 5. Pros vs Cons Balanced Grid
    pros_cons_html = ""
    if pros or cons:
        pros_li = "".join(f"<li style='margin-bottom:6px;'>{html.escape(x)}</li>" for x in pros)
        cons_li = "".join(f"<li style='margin-bottom:6px;'>{html.escape(x)}</li>" for x in cons)
        pros_cons_html = f"""
  <div style="display:grid; grid-template-columns:repeat(auto-fit, minmax(260px, 1fr)); gap:12px; margin:22px 0;">
    <div class="mm-pros-box" style="background:#f0fdf4; border:1px solid #bbf7d0; border-left:4px solid #047857; border-radius:10px; padding:14px 16px;">
      <div style="font-size:15px; font-weight:800; color:#065f46; margin-bottom:8px;">&#10004; {html.escape(ui['pros_title'])}</div>
      <ul style="margin:0; padding-left:18px; font-size:14.2px; color:#1e293b; line-height:1.68;">{pros_li}</ul>
    </div>
    <div class="mm-cons-box" style="background:#fef2f2; border:1px solid #fecaca; border-left:4px solid #b91c1c; border-radius:10px; padding:14px 16px;">
      <div style="font-size:15px; font-weight:800; color:#991b1b; margin-bottom:8px;">&#9888; {html.escape(ui['cons_title'])}</div>
      <ul style="margin:0; padding-left:18px; font-size:14.2px; color:#1e293b; line-height:1.68;">{cons_li}</ul>
    </div>
  </div>"""

    # 6. Bottom Line Box
    bl_html = ""
    if bottom_line:
        bl_html = f"""
  <div class="mm-pc-box" style="background:#f8fafc; border:1px solid #cbd5e1; border-left:4px solid {accent_col}; border-radius:10px; padding:15px 18px; margin:20px 0;">
    <p style="margin:0; font-size:15.2px; color:#0f172a; line-height:1.78; font-weight:500;">{html.escape(bottom_line)}</p>
  </div>"""

    # 7. FAQs
    faq_cards_list = []
    for f in faqs:
        q_clean = re.sub(r"^(?:Q|प्र|પ્ર)\s*[:：]\s*", "", str(f["q"]), flags=re.I).strip()
        faq_cards_list.append(
            f"<div class='mm-pc-box' style='background:#f8fafc; border:1px solid #e2e8f0; border-radius:8px; padding:13px 15px; margin-bottom:10px;'>"
            f"<h3 style='margin:0 0 6px 0; font-size:15.5px; font-weight:700; color:#0f172a;'>{html.escape(ui['q_prefix'])} {html.escape(q_clean)}</h3>"
            f"<p style='margin:0; color:#334155; font-size:14.5px; line-height:1.7;'>{html.escape(str(f['a']))}</p></div>"
        )
    faq_cards = "".join(faq_cards_list)

    # 8. Related Links (Original Full IPO Review + Hub + Recent Posts)
    rel_li = []
    orig_urls = item.get("urls") or {}
    orig_u = str(orig_urls.get(lc) or orig_urls.get("en") or "").strip()
    if orig_u:
        if orig_u.startswith("/"):
            orig_u = f"{SITE_BASE_URL}{orig_u}"
        rel_li.append(f"<li style='margin-bottom:7px;'><a href='{html.escape(orig_u, quote=True)}' style='color:#b91c1c; font-weight:700; text-decoration:none;'>{html.escape(item.get('company', ''))} — {html.escape(ui['orig_review_lbl'])}</a></li>")
    for rp in (related_posts or [])[:2]:
        rp_langs = rp.get("langs") if isinstance(rp.get("langs"), dict) else {}
        rp_loc = rp_langs.get(lc) if isinstance(rp_langs.get(lc), dict) else {}
        rp_u = str(rp_loc.get("url") or rp.get("url") or "").strip()
        rp_t = str(rp_loc.get("title") or rp.get("title") or "").strip()
        if rp_u.startswith("/"):
            rp_u = f"{SITE_BASE_URL}{rp_u}"
        if rp_u and rp_t and rp_u != orig_u:
            rel_li.append(f"<li style='margin-bottom:7px;'><a href='{html.escape(rp_u, quote=True)}' style='color:#b91c1c; font-weight:700; text-decoration:none;'>{html.escape(rp_t)}</a></li>")

    esc_title = html.escape(title, quote=True)
    return f"""
<script type="application/ld+json">{news_schema}</script>
{faq_schema_tag}
<style>
{gt_css}
  body.dark-mode .mm-pc-art {{ color:#e2e8f0 !important; }}
  body.dark-mode .mm-pc-art p, body.dark-mode .mm-pc-art li {{ color:#cbd5e1 !important; }}
  body.dark-mode .mm-pc-art h2, body.dark-mode .mm-pc-art h3 {{ color:#f8fafc !important; }}
  body.dark-mode .mm-pc-art .mm-pc-box, body.dark-mode .mm-pc-art .mm-disclaimer {{ background:#161d28 !important; border-color:#253041 !important; color:#cbd5e1 !important; }}
  body.dark-mode .mm-pc-art .mm-pc-box div, body.dark-mode .mm-pc-art .mm-pc-box h3, body.dark-mode .mm-pc-art .mm-pc-box strong {{ color:#f8fafc !important; }}
  body.dark-mode .mm-pc-art .mm-pros-box {{ background:#0f291e !important; border-color:#166534 !important; }}
  body.dark-mode .mm-pc-art .mm-pros-box div {{ color:#86efac !important; }}
  body.dark-mode .mm-pc-art .mm-cons-box {{ background:#2a1215 !important; border-color:#7f1d1d !important; }}
  body.dark-mode .mm-pc-art .mm-cons-box div {{ color:#fca5a5 !important; }}
  body.dark-mode .mm-pc-art .mm-also-read {{ background:#1b151a !important; border-color:#4c1d24 !important; border-left-color:#ef4444 !important; }}
  body.dark-mode .mm-pc-art .mm-also-read div {{ color:#f8fafc !important; }}
  body.dark-mode .mm-pc-art .mm-also-read a {{ color:#f87171 !important; }}
</style>
<article id="mm-ipo-close-{uid_short}-{lc}" class="mm-pc-art" data-writing-style="ipo-post-close-{stance}" style="font-family: {ui['font_css']}; line-height: 1.82; color: #1e293b;">
  <figure style="text-align:center; margin:0 0 16px 0;">
    <img src="{hero_ph}" alt="{esc_title}" title="{esc_title}" width="1280" height="720" loading="eager" fetchpriority="high" style="width:100%; max-width:820px; height:auto; border-radius:12px; box-shadow:0 4px 16px rgba(15,23,42,0.10);" />
    <figcaption style="font-size:12.5px; color:#64748b; margin-top:6px;">{esc_title} | Market Munafa</figcaption>
  </figure>
  <p style="font-size:13px; color:#64748b; text-align:center; margin:0 0 14px 0;">
    <strong>{html.escape(kicker_txt)}</strong> &nbsp;|&nbsp; <time datetime="{now_iso}">{ist_disp}</time>
  </p>
  {langbar_html}
  <p style="font-size:16.2px; color:#0f172a; line-height:1.82; margin-bottom:18px; font-weight:500;">{html.escape(intro)}</p>
  {hl_html}
  {scorecard_html}
  {peer_html}
  {sections_html}
  {pros_cons_html}
  {bl_html}
  {f'<div style="margin:26px 0 18px 0;"><h2 style="color:#0f172a; font-size:20px; margin:0 0 12px 0; border-left:4px solid {accent_col}; padding-left:10px;">{html.escape(ui["faq_title"])}</h2>{faq_cards}</div>' if faq_cards else ''}
  <div class="mm-also-read" style="margin-top:24px; padding:16px 18px; background:#fffafa; border:1px solid #fecaca; border-left:4px solid #b91c1c; border-radius:8px;">
    <div style="font-size:16px; font-weight:800; color:#0f172a; margin-bottom:10px;">{html.escape(ui['also_read'])}</div>
    <ul style="margin:0; padding-left:20px; line-height:1.75;">
      {"".join(rel_li)}
      <li style="margin-bottom:6px;"><a href="{SITE_BASE_URL}/ipo-fundamental" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['hub_lbl'])}</a></li>
      <li style="margin-bottom:6px;"><a href="{SITE_BASE_URL}/orders" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['orders_lbl'])}</a></li>
      <li style="margin-bottom:6px;"><a href="{SITE_BASE_URL}/results" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['results_lbl'])}</a></li>
      <li><a href="{SITE_BASE_URL}/tools" style="color:#b91c1c; font-weight:700; text-decoration:none;">{html.escape(ui['tools_lbl'])}</a></li>
    </ul>
  </div>
  <hr style="margin:22px 0; border:0; border-top:1px solid #e2e8f0;" />
  <div class="mm-disclaimer" style="background:#f8fafc; padding:13px 16px; border-radius:8px; border:1px solid #e2e8f0; font-size:13px; color:#475569;">
    <strong>{html.escape(ui['disclaimer_lbl'])}:</strong> {html.escape(ui['disclaimer_txt'])}
  </div>
</article>
{gt_script}
"""


def _sanitize_slug(raw_slug: str, short_co: str, lc: str, stance: str, other_slug: str = "") -> str:
    co_toks = [w for w in re.sub(r"[^a-z0-9]+", " ", short_co.lower()).split() if len(w) >= 2][:2]
    raw_toks = [w for w in re.sub(r"[^a-z0-9]+", " ", str(raw_slug or "").lower()).split() if len(w) >= 2]
    kept = list(co_toks)
    seen = set(kept)
    for w in raw_toks:
        if w in seen or re.fullmatch(r"20\d{2}", w):
            continue
        seen.add(w)
        kept.append(w)
        if len(kept) >= 7:
            break
    if len(kept) <= len(co_toks):
        if lc == "hi":
            kept.extend(["ipo", "hold-kare-ya-beche" if stance != "negative" else "long-term-risk"])
        else:
            kept.extend(["ipo", "hold-or-sell" if stance != "negative" else "long-term-risk"])
    slug = re.sub(r"-{2,}", "-", "-".join(kept)).strip("-")[:62].rstrip("-")
    if lc == "hi" and other_slug and slug == other_slug:
        slug = f"{slug[:46].rstrip('-')}-hindi-guide"
    return slug


def send_telegram_alert(item: dict, eval_info: dict, urls: dict):
    if not SEND_TO_TELEGRAM or not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        return
    stance_gu = (
        "🟢 મજબૂત ફંડામેન્ટલ (Hold vs Post-Listing Buy)"
        if eval_info["stance"] == "positive"
        else ("🔴 ઊંચું જોખમ / સાવચેતી (Long-Term Risk Check)" if eval_info["stance"] == "negative" else "🔵 સંતુલિત ફંડામેન્ટલ (Listing Gain vs Long-Term)")
    )
    en_u = urls.get("en", "")
    hi_u = urls.get("hi", "")
    lines = [
        f"📌 <b>{html.escape(item.get('company', ''))} IPO — બંધ થયા બાદની રણનીતિ</b>",
        f"📊 સ્કોર: <b>{html.escape(eval_info['score_display'])}</b> ({eval_info['normalized_pct']}%)" if eval_info["normalized_pct"] is not None else "",
        f"🎯 સ્થિતિ: {stance_gu}",
        "",
        "• શેર લાગ્યા હોય તો લાંબો સમય રાખવા કે વેચવા?",
        "• IPO ના લાગ્યો હોય તો લિસ્ટિંગ બાદ ખરીદવા યોગ્ય?",
        f"\n🌐 <a href=\"{html.escape(en_u, quote=True)}\"><b>Read Full Guide (English + ગુજરાતી / All Languages)</b></a>" if en_u else "",
        f"🔗 <a href=\"{html.escape(hi_u, quote=True)}\"><b>हिन्दी में पूरा विश्लेषण पढ़ें</b></a>" if hi_u else "",
        "\n✅ <b>Market Munafa</b> (માત્ર શૈક્ષણિક માહિતી, રોકાણ સલાહ નથી)",
    ]
    text = "\n".join(x for x in lines if x is not None and (x != "" or True)).strip()
    try:
        requests.post(
            f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage",
            data={"chat_id": TELEGRAM_CHAT_ID, "text": text, "parse_mode": "HTML", "disable_web_page_preview": False},
            timeout=15,
        )
    except Exception as exc:
        log.warning("Telegram alert warning: %s", exc)


# ==============================================================================
# 9. MAIN RUNNER
# ==============================================================================
def main():
    parser = argparse.ArgumentParser(description="Market Munafa IPO Closing-Day Fundamental Strategy Bot")
    parser.add_argument("--company", default="", help="Optional: target a specific IPO company name (e.g. 'Supreet Chemicals') regardless of date")
    parser.add_argument("--lookback-days", type=int, default=0, help="Include IPOs that closed up to N days ago (default 0 = today only)")
    parser.add_argument("--force-time", action="store_true", help="Run even before 5:00 PM IST")
    parser.add_argument("--dry-run", action="store_true", help="Generate & test locally without publishing to GitHub")
    args = parser.parse_args()

    now_ist = get_ist_now()
    today_d = now_ist.date()
    date_display = now_ist.strftime("%d %b %Y")
    target_company = str(args.company or os.getenv("TARGET_IPO_COMPANY", "")).strip()

    if not target_company and not args.force_time and args.lookback_days == 0 and now_ist.hour < MIN_CLOSE_HOUR_IST:
        log.info("⏳ Current IST hour is %02d:%02d (< %02d:00 PM IST IPO close time). Skipping until bidding closes.", now_ist.hour, now_ist.minute, MIN_CLOSE_HOUR_IST)
        return

    conn = init_db()
    hub_items = fetch_ipo_fundamentals_hub()
    if not hub_items:
        log.warning("⚠️ No IPO items loaded from data/ipo-fundamentals.json.")
        return

    recent_posts = fetch_existing_posts(limit=120) if not args.dry_run else []
    live_slugs = set()
    for rp in (recent_posts or []):
        if isinstance(rp, dict):
            for u in [rp.get("slug"), rp.get("url")] + [(v.get("url") if isinstance(v, dict) else "") for v in (rp.get("langs") or {}).values()]:
                if u:
                    live_slugs.add(re.sub(r"\.html?$", "", str(u).strip().lower().rstrip("/").rsplit("/", 1)[-1]))

    # Select eligible IPOs closing today (or matching --company / --lookback-days)
    selected = []
    for it in hub_items:
        comp = str(it.get("company") or "").strip()
        sc = it.get("scorecard")
        if not comp or not isinstance(sc, dict) or not (sc.get("rows") or sc.get("normalized_pct") is not None):
            continue
        if not has_confirmed_price_band(it):
            continue
        open_d, close_d = extract_open_close_dates(it)
        if target_company:
            if target_company.lower() not in comp.lower():
                continue
            close_ymd = close_d.isoformat() if close_d else today_d.isoformat()
        else:
            if close_d is None:
                continue
            days_ago = (today_d - close_d).days
            if not (0 <= days_ago <= max(0, args.lookback_days)):
                continue
            close_ymd = close_d.isoformat()

        ipo_key = _norm_company_key(comp)
        if not ipo_key:
            continue
        if not args.dry_run and is_ipo_post_close_done(conn, ipo_key, close_ymd):
            log.info("⏭️ Post-close strategy article already published for %s (close=%s).", comp, close_ymd)
            continue

        # Also check live website slugs so a fresh GitHub runner without SQLite cache never duplicates!
        co_slug_probe = re.sub(r"[^a-z0-9]+", "-", re.sub(r"\b(limited|ltd|private|pvt)\b", "", comp, flags=re.I).lower()).strip("-")
        already_live = any(
            (co_slug_probe and co_slug_probe[:12] in sl) and any(tag in sl for tag in ("hold-or-sell", "hold-kare", "post-listing", "long-term-risk", "buy-after-listing"))
            for sl in live_slugs
        )
        if already_live and not target_company:
            log.info("⏭️ Live website already has post-close guide for %s — marking seen.", comp)
            mark_ipo_post_close_done(conn, ipo_key, comp, close_ymd, "", "", "existing")
            continue

        selected.append((it, ipo_key, close_ymd))
        if len(selected) >= MAX_POSTS_PER_RUN:
            break

    if not selected:
        log.info("ℹ️ No IPOs closing today (%s) with pending post-close fundamental guides.", date_display)
        return

    for item, ipo_key, close_ymd in selected:
        comp = item["company"]
        eval_info = evaluate_ipo_fundamental_stance(item)
        log.info(
            "🔥 Processing IPO Post-Close Guide: %s | Close=%s | Score=%s (%s%%) | Stance=%s",
            comp, close_ymd, eval_info["score_display"], eval_info["normalized_pct"], eval_info["stance"].upper(),
        )

        kw_pack = mine_post_close_ipo_keywords(comp, eval_info["stance"])
        log.info("📈 Mined Google Trends/Suggest keywords | EN=%s | HI=%s", kw_pack["en"][:4], kw_pack["hi"][:3])

        uid_short = hashlib.md5(f"{ipo_key}|{close_ymd}".encode()).hexdigest()[:8]
        lang_payloads = {}
        en_draft = None
        en_slug = ""
        hi_slug = ""

        for lc in ACTIVE_LANGS:
            log.info("   ✍️ [%s] Writing 100%% human post-close strategy article...", lc.upper())
            draft = generate_post_close_lang(
                item, eval_info, kw_pack, lc, date_display,
                en_title_ref=str((en_draft or {}).get("seo_title") or ""),
            )
            if lc == "en":
                en_draft = draft
                en_slug = _sanitize_slug(draft.get("url_slug") or draft.get("seo_title") or "", kw_pack["short_company"], "en", eval_info["stance"])
                lc_slug = en_slug
            else:
                hi_slug = _sanitize_slug(draft.get("url_slug") or "", kw_pack["short_company"], "hi", eval_info["stance"], other_slug=en_slug)
                lc_slug = hi_slug

            art_html = build_post_close_html(lc, draft, item, eval_info, kw_pack, now_ist, uid_short, recent_posts)
            lang_payloads[lc] = {
                "title": draft["seo_title"],
                "slug": lc_slug,
                "body_html": art_html,
                "description": str(draft.get("meta_description") or draft["seo_title"])[:155],
            }
            time.sleep(1.0)

        cf_prompt = str((en_draft or {}).get("cf_image_prompt") or "").strip()
        thumb_path = create_cf_post_close_thumbnail(item, eval_info, cf_prompt, uid_short)
        log.info("🖼️ Cloudflare AI Thumbnail ready: %s", thumb_path)

        if args.dry_run or not POST_TO_WEBSITE:
            log.info("🧪 Dry-run complete for %s | EN slug=/%s | HI slug=/%s", comp, en_slug, hi_slug)
            continue

        pub_res = publish_multilingual_to_website(
            lang_payloads=lang_payloads,
            labels=["IPO", "MARKET NEWS"],
            thumb_url="",
            local_thumb_path=thumb_path or None,
            custom_slug=en_slug,
            auto_redirect=False,
        )
        urls = pub_res.get("urls") or {"en": pub_res.get("url", "")}
        mark_ipo_post_close_done(conn, ipo_key, comp, close_ymd, en_slug, hi_slug, eval_info["stance"])
        send_telegram_alert(item, eval_info, urls)

        log.info("🎉 Published IPO Closing-Day Strategy Post for %s:", comp)
        for lc, u in urls.items():
            log.info("   🔗 [%s] %s", lc.upper(), u)


if __name__ == "__main__":
    main()
