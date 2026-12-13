"""Shared typography, checked fonts, navigation and pinned Lean links."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

ROOT = Path(__file__).resolve().parents[1]
AUTHOR = "Marcus Henglein"
REV = "286453504f87535be53e68d4a908227d9e839460"
LOCAL = f"https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/{REV}/"
TLCA = "https://tlca.di.unito.it/opltlca/problem11.pdf"
DAVID = "https://arxiv.org/pdf/0905.1032#page=13"
DR = "https://github.com/mrhaandi/lambda-cap/blob/3b08f0d5d693355b967d26f7560890da030458c8/MainResult.v#L19-L51"
SSTS = "https://github.com/uds-psl/coq-library-undecidability/blob/11c41e0637f0c5219ad1c4c92d11609b7e072c31/theories/StringRewriting/"
ORDINARY = "https://arxiv.org/pdf/2503.09831#page=18"
COMPUTATION = "https://www.enseignement.polytechnique.fr/informatique/INF412/uploads/Main/polyinf412english-goodINF412ENGLISH.pdf#page=125"
MARKS = "https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72"
FONT_URL = "https://github.com/dejavu-fonts/dejavu-fonts/releases/download/version_2_37/dejavu-fonts-ttf-2.37.zip"
FONT_HASH = "7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a"
W, H = A4
L, R = 49, W - 49
INK, SEA, GREY, FAINT, TINT = map(HexColor, ["#172943", "#006960", "#40576A", "#BFCFD3", "#EEF6F4"])
DATE = "13 December 2026"
CURRY = "https://arxiv.org/pdf/1510.03794#page=2"
URZY = "https://doi.org/10.1017/S096012950200381X"


def fonts(archive):
    data = archive.read_bytes() if archive else subprocess.check_output(
        ["curl", "--proto", "=https", "-fsSL", "--retry", "3", FONT_URL])
    if sha256(data).hexdigest() != FONT_HASH:
        raise ValueError("Unexpected font archive")
    with ZipFile(BytesIO(data)) as z:
        for short, name in [("Sans", "Sans"), ("Bold", "Sans-Bold"),
                            ("Text", "Serif"), ("Title", "Serif-Bold")]:
            font = BytesIO(z.read("dejavu-fonts-ttf-2.37/ttf/DejaVu" + name + ".ttf"))
            pdfmetrics.registerFont(TTFont(short, font))


def source(file, name):
    """Link to one named declaration and detect line drift on rebuild."""
    lines = (ROOT / file).read_text().splitlines()
    pattern = re.compile(r"(?:theorem|def|noncomputable def|abbrev|inductive|structure) " + re.escape(name) + r"(?=$|\s)")
    hits = [i for i, line in enumerate(lines, 1) if pattern.match(line)]
    if len(hits) != 1:
        raise ValueError(f"Cannot locate {name} in {file}")
    return LOCAL + file + "#L" + str(hits[0])


def lean(unit, name):
    return source("formal/FrontierResearch/" + unit + ".lean", name)


def core(unit, name):
    suffix = "/" + unit if unit else ""
    return source("standalone/OneRedex" + suffix + ".lean", name)


def width(text, font, size):
    return pdfmetrics.stringWidth(text, font, size)


class Page:
    def __init__(self, pdf, number, topic, title, links):
        self.pdf, self.number, self.links = pdf, number, links
        key = f"page-{number}"
        pdf.bookmarkPage(key)
        pdf.addOutlineEntry(title, key)
        if number == 1:
            pdf.showOutline()
        self.put(L, 39, "TLCA   /   11      •      INTERSECTION TYPES", "Bold", 9, SEA)
        self.put(R, 39, topic.upper(), "Bold", 9, GREY, "right")
        self.rule(51)
        self.put(L, 87, title, "Title", 21.2)
        self.y = 111

    def rule(self, y):
        self.pdf.setStrokeColor(FAINT)
        self.pdf.setLineWidth(0.65)
        self.pdf.line(L, H-y, R, H-y)

    def put(self, x, y, text, font, size, color=INK, align="left", url=None):
        missing = [c for c in text if ord(c) not in pdfmetrics.getFont(font).face.charWidths]
        if missing:
            raise ValueError(f"Missing {font} glyphs {missing}")
        w = width(text, font, size)
        x -= {"left": 0, "center": w/2, "right": w}[align]
        if x < L-.1 or x+w > R+.1 or y > H-20:
            raise ValueError(f"Outside text area {x:.1f} to {x+w:.1f} at {y}: {text}")
        self.pdf.setFont(font, size)
        self.pdf.setFillColor(color)
        self.pdf.drawString(x, H-y, text)
        if url:
            self.pdf.linkURL(url, (x-1, H-y-3, x+w+1, H-y+size), thickness=0)
            self.links.append(url)

    def para(self, body, *, lead=False, gap=6):
        body_style = getattr(self.pdf, "body_style", ("Text", 10.75, 14.7))
        font, size, line = ("Sans", 12.0, 16.4) if lead else body_style
        row = ""
        for word in body.split():
            added = (row + " " + word).strip()
            if width(added, font, size) > R-L:
                self.put(L, self.y, row, font, size)
                self.y += line
                row = word
            else:
                row = added
        if row:
            self.put(L, self.y, row, font, size)
            self.y += line + gap

    def heading(self, title):
        self.y += 3
        self.put(L, self.y, title, "Bold", 11.8, SEA)
        self.y += 18

    def math(self, *lines, highlight=False, size=12.7):
        if highlight:
            self.pdf.setFillColor(TINT)
            self.pdf.rect(L, H-self.y-18*len(lines)+2, R-L, 18*len(lines)+14, fill=1, stroke=0)
            self.y += 3
        for line in lines:
            self.put(W/2, self.y, line, "Sans", size, SEA if highlight else INK, "center")
            self.y += 18
        self.y += 10 if highlight else 4

    def finish(self, rows):
        print(f"Page {self.number} ends at {self.y:.0f} pt")
        if self.y > 741:
            raise ValueError(f"Page {self.number} text too close to source notes")
        self.rule(744)
        for i, (kind, refs) in enumerate(rows):
            y, x = 763 + i*17, L + 64
            self.put(L, y, kind, "Bold", 8.7, GREY)
            for label, target in refs:
                self.put(x, y, label, "Sans", 9.0, SEA, url=target)
                x += width(label, "Sans", 9.0) + 16
        self.put(L, 811, f"{DATE}    /    {AUTHOR}    /    AI-assisted research, proofs and writing", "Sans", 8.6, GREY)
        self.put(R, 811, f"{self.number}   /   {self.pdf.total_pages}", "Bold", 9, INK, "right")
        self.pdf.showPage()


def finish(p, rows):
    p.finish(rows)
