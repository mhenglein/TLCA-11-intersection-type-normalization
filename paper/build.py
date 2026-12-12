"""Typeset the companion from this file, then verify the PDF and source references."""
import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

from pypdf import PdfReader
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output/pdf/one-redex-is-enough.pdf"
LOCAL = "https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/"
TLCA = "https://tlca.di.unito.it/opltlca/problem11.pdf"
DAVID = "https://arxiv.org/pdf/0905.1032#page=13"
ORDINARY = "https://arxiv.org/pdf/2503.09831#page=18"
FONT_URL = "https://github.com/dejavu-fonts/dejavu-fonts/releases/download/version_2_37/dejavu-fonts-ttf-2.37.zip"
FONT_HASH = "7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a"
W, H = A4
L, R = 49, W - 49
INK, SEA, GREY, FAINT, TINT = map(HexColor, ["#172943", "#006960", "#40576A", "#BFCFD3", "#EEF6F4"])
TITLE = "One redex is enough"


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
    """Link to a unique named definition and detect line drift on rebuild."""
    lines = (ROOT / file).read_text().splitlines()
    pattern = re.compile(r"(?:theorem|def|abbrev|inductive) " + re.escape(name) + r"(?=$|\s)")
    hits = [i for i, line in enumerate(lines, 1) if pattern.match(line)]
    if len(hits) != 1:
        raise ValueError(f"Cannot locate {name} in {file}")
    return LOCAL + file + "#L" + str(hits[0])


def lean(unit, name):
    return source("formal/FrontierResearch/" + unit + ".lean", name)


def width(t, font, size):
    return pdfmetrics.stringWidth(t, font, size)


class Page:
    def __init__(self, pdf, number, topic, title, links):
        self.pdf, self.number, self.links = pdf, number, links
        self.put(L, 39, "TLCA   /   11      •      INTERSECTION TYPES", "Bold", 9, SEA)
        self.put(R, 39, topic.upper(), "Bold", 9, GREY, "right")
        self.rule(51)
        self.put(L, 87, title, "Title", 22.2)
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

    def para(self, body, *, lead=False):
        font, size, line = ("Sans", 12.25, 17.4) if lead else ("Text", 11.2, 16.2)
        row = ""
        for word in body.split():
            added = (row + " " + word).strip()
            if width(added, font, size) > R-L:
                self.put(L, self.y, row, font, size)
                self.y += line
                row = word
            else:
                row = added
        self.put(L, self.y, row, font, size)
        self.y += line + 8

    def heading(self, title):
        self.y += 4
        self.put(L, self.y, title, "Bold", 12.2, SEA)
        self.y += 20

    def math(self, *lines, highlight=False):
        if highlight:
            self.pdf.setFillColor(TINT)
            self.pdf.rect(L, H-self.y-20*len(lines)+2, R-L, 20*len(lines)+16, fill=1, stroke=0)
            self.y += 4
        for line in lines:
            self.put(W/2, self.y, line, "Sans", 13.2, SEA if highlight else INK, "center")
            self.y += 20
        self.y += 14 if highlight else 6

    def finish(self, rows):
        print(f"Page {self.number} ends at {self.y:.0f} pt")
        if self.y > 741:
            raise ValueError("Text too close to source notes")
        self.rule(744)
        for i, (kind, refs) in enumerate(rows):
            y, x = 763 + i*17, L + 64
            self.put(L, y, kind, "Bold", 8.7, GREY)
            for label, target in refs:
                self.put(x, y, label, "Sans", 9.15, SEA, url=target)
                x += width(label, "Sans", 9.15) + 16
        self.put(L, 811, "12 December 2026     /     TLCA 11 project     /     AI-assisted research and formalization", "Sans", 8.6, GREY)
        self.put(R, 811, f"{self.number}   /   4", "Bold", 9, INK, "right")
        self.pdf.showPage()


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=1, lang="en")
    pdf.setCreator("TLCA 11 project / paper/build.py")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 11 project")
    pdf.setSubject("A condition on type equations for strong normalization in system D")

    p = Page(pdf, 1, "The question", TITLE, links)
    p.para("Suppose some typed term can run forever. Then a closed function "
           "with no work left inside it can do the same when given the identity "
           "function. Yet that very call can return the identity in three steps.", lead=True)

    p.heading("What could go wrong in three steps?")
    p.para("Write I = λx.x. Hide a computation inside an argument B that the function "
           "λu.I will discard. In B, put a fresh variable z in front of every call. "
           "The only initial redex, a place where beta reduction can start, is the outer call.")
    p.math("(λz. z (λu.I) B) I    →    I (λu.I) B[I/z]",
           "→    (λu.I) B[I/z]    →    I", highlight=True)
    p.para("At the last step we can instead work inside B[I/z]. Replacing z by I "
           "has unlocked the entire hidden computation. Strong normalization "
           "requires every choice of reductions to finish, including that one.")

    p.heading("Which equations are safe?")
    p.para("TLCA problem 11 asks for a condition on a finite set E of equations "
           "between intersection types. We use Curry-style system D on pure lambda terms. "
           "Types are atoms, arrows and binary intersections. The rules are variable "
           "lookup, arrow introduction and elimination, pairing two typings of the "
           "same term, and either projection. There is no universal type.")
    p.para("Conversion can replace a result type by any type in its congruence class "
           "under E. The atoms in the equations are fixed. We add no substitution "
           "schema or subtyping rule. E is safe if every typable term in every finite "
           "context strongly normalizes, including under binders.")
    p.heading("The result")
    p.para("It suffices to test the calls above, all at the same result type o → o. "
           "Page 2 proves the reduction. Page 3 gives an equivalent condition using "
           "only operations on types. It is an infinite criterion. Page 4 gives a "
           "finite sufficient test that covers the original example.")
    p.heading("What changes when the equations are removed?")
    p.para("Ask whether the same call can still be typed, allowing all of its "
           "types to change. Without equations, typability is equivalent to strong "
           "normalization. The key is that we need this comparison only for a fixed "
           "family of closed normal functions with one prescribed input.")
    p.finish([("Question", [("Urzyczyn, TLCA problem 11", TLCA), ("Rules", lean("Rules","Has")),
                             ("Congruence", lean("Rules","Equal"))]),
              ("Lean", [("Full reduction", lean("Terms","Step")), ("Finite contexts", lean("Rules","finite_iff")),
                         ("Three-step theorem", lean("Identity","three_iff"))])])

    p = Page(pdf, 2, "The reduction", "How to hide any computation", links)
    p.para("Given a derivation of M at any type, abstract over its free variables "
           "to get a closed N. Any infinite reduction of M persists under these "
           "lambdas. Put U = (λu.I) N. Whatever the type of N, we can give U "
           "the fixed type o → o, with o any one chosen atom.")

    p.heading("One fresh variable delays every application")
    p.para("Use a fresh z throughout. Rename bound variables to avoid capture. "
           "Write G for the following operation, with application read from the left.")
    p.math("G(x) = x                 G(λx.P) = λx.G(P)",
           "G(P Q) = z G(P) G(Q)", highlight=True)
    p.para("Every new application has head z. Induction gives a beta-normal "
           "G(U), even under binders. Thus F = λz.G(U) is closed and normal. "
           "Taking B = G(N) gives the three steps on page 1. Alternatively, "
           "after the first step, contract just the introduced identity calls. "
           "This recovers U and lets us keep reducing N.")

    p.heading("An example that really can loop")
    p.para("Take N = δ δ, where δ = λx.x x. For D₀ = λx.z x x, the hidden "
           "argument B becomes z D₀ D₀. It has no redex. Substituting I for z "
           "and contracting the three inserted calls recovers δ δ, which reduces "
           "to itself. Page 4 gives one equation that lets us type this example.")

    p.heading("Why a single declaration for z suffices")
    p.para("At each application rule, the function has some type A = S → T. "
           "To pass it through z unchanged we need z at A → A. Collect these "
           "requests from the finite derivation into one intersection D. Use a "
           "dummy request (o → o) → (o → o) when there are none.")
    p.para("Project each needed component of D at its use. At an intersection "
           "introduction collect requests from both derivations. Both now type the "
           "same G(P) under the same declaration. Under a lambda the same z "
           "remains free. Conversion simply reinstates the original equality.")
    p.math("⊢ F : D → (o → o)             ⊢ I : D             ⊢ F I : o → o")
    p.para("I has each component by arrow introduction alone. Pair these typings "
           "to get D. If every such F I strongly normalizes then U, N and M must "
           "do so. Conversely, safety includes every such call. No preservation "
           "of types along beta reduction was assumed.")
    p.finish([("Lean", [("Close M", lean("Identity","close_term")), ("Normality", lean("Identity","guard_normal")),
                         ("Typing", lean("Identity","guarded")), ("Recover U", lean("Identity","single_reduces"))]),
              ("Witness", [("Three steps", lean("Identity","erase_in_three")), ("All obligations", lean("Identity","make_probe")),
                            ("Failing instance", lean("Witness","balanced_failure"))])])

    p = Page(pdf, 3, "The characterization", "A condition on types alone", links)
    p.para("Build type tables X. At a context g, X(g) is a set of result types. "
           "Write cl for closure under pairing, projection and conversion. "
           "Define three operations. Here a :: g adds the first declaration.")
    p.math("Pᵢ(g) = cl { g(i) }",
           "L(X)(g) = cl { a → b  |  b ∈ X(a :: g) }",
           "(X · Y)(g) = cl { b  |  some a has a → b ∈ X(g) and a ∈ Y(g) }")
    p.para("Generate two classes at each arity k. A head table starts as Pᵢ "
           "for 0 ≤ i < k and may be multiplied on the right by a full table of "
           "arity k. A full table is a head table or L of a full table at arity "
           "k + 1. Only finite constructions count. Run the same construction "
           "twice, with closure under E on the left and no equations on the right.")

    p.heading("Theorem. E is safe exactly when the following test holds.")
    p.para("For every resulting pair X, Y of full tables at arity zero, use the "
           "empty context. If X contains D → (o → o) for some nonempty intersection "
           "D of types (a → b) → (a → b), then Y must contain some c → d with "
           "c in the ordinary table L(P₀). Neither c nor d is prescribed.")
    p.para("Every generated Y already contains an ordinary type. What matters is "
           "whether some arrow in Y accepts the identity. The constructions have "
           "unbounded size, so this test gives no decision procedure.")

    p.heading("Why it works")
    p.para("These operations compute all typings exactly. Read back past the last "
           "intersection and conversion rules to reach lookup, abstraction or application. "
           "Replaying those final rules gives precisely cl. A head table represents "
           "a variable with normal arguments. Full tables represent all normal forms. "
           "Arity zero makes them closed. Both tables represent the same F.")
    p.para("The left premise types F I using page 2. If E is safe, F I strongly "
           "normalizes, so it has an ordinary intersection typing. The application "
           "rule gives the desired match with L(P₀), the ordinary table of I. "
           "Conversely the match types F I without equations, so it strongly "
           "normalizes. Page 2 then gives safety for every original derivation.")
    p.para("The ordinary equivalence is checked from scratch. For completeness, "
           "undo head reduction using a type for the argument even when erased. "
           "Intersect demands on each substituted variable. For soundness use "
           "the candidate interpretation on page 4 with no equations.")
    p.finish([("Lean", [("Tables", lean("Tables","table_app")), ("Generation", lean("Basis","Basis.realize")),
                         ("Completeness", lean("Complete","ordinary_iff")), ("Main iff", lean("Identity","tlca11"))]),
              ("Related", [("Barenbaum et al., Corollary 4.1", ORDINARY), ("Inverse substitution", lean("Contexts","Has.inverse")), ("Nonempty", lean("Basis","Basis.ordinary"))])])

    p = Page(pdf, 4, "Two applications", "Why the extra arrow is harmless", links)
    p.para("The problem sheet asks about the following pair. David and Nour "
           "already reported it as strongly normalizing. We give a checked proof "
           "and extend the construction to finite families.")
    p.math("A = (B → A) ∩ (A → A)                 B = A → B", highlight=True)
    p.heading("Put the two components in opposite orders")
    p.para("Interpret types by reducibility candidates, sets of strongly normalizing "
           "terms closed under reduction, renaming and neutral expansion. Use "
           "intersection for ∩. X ⇒ Y contains strongly normalizing functions that, "
           "after any renaming, send every member of X into Y. If the equations hold "
           "as set equalities, induction on typing with substitutions proves safety.")
    p.para("First omit A ⇒ A. Order pairs by increasing A and decreasing B. "
           "The map (A,B) ↦ (B ⇒ A, A ⇒ B) is increasing, since an arrow reverses "
           "inclusion in its input. Candidates have all meets and joins. Intersect "
           "the upper bounds to obtain a join. Thus the map has a least fixed point.")
    p.para("Swapping its components gives another fixed point. Leastness gives "
           "(A,B) ≤ (B,A), hence A ⊆ B. A function accepting every B already "
           "accepts every A. Restoring the omitted conjunct changes nothing.")
    p.heading("A finite family of certificates")
    p.para("Given expressions Tᵢ, split each atom xᵢ into Aᵢ and Bᵢ. For the "
           "equation defining Aᵢ, take Tᵢ and use A names in positive positions "
           "and B names in negative ones, reversing signs at arrow inputs. Swap "
           "names to define Bᵢ. At the least fixed point, Aᵢ ⊆ Bᵢ for every i. "
           "In each first equation we may therefore conjoin Tᵢ with all names "
           "set to A. Taking one expression x → x gives the printed pair.")
    p.heading("A small failure with balanced occurrence counts")
    p.math("a ∩ (a → (b → b)) = (a ∩ (a → b)) → b")
    p.para("Give x the type a ∩ (a → b). Then δ = λx.x x has the type on the "
           "right. Convert to the left and project both components. Now δ δ "
           "has type b → b and reduces to itself. Even the sign counts of each "
           "atom agree on the two sides. That balance alone cannot ensure safety.")
    p.finish([("Source", [("David and Nour, §6, item 1", DAVID), ("Model soundness", lean("Sound","Models.safe"))]),
              ("Lean", [("Swap", lean("Example","nested")),
                         ("Example", lean("Example","printed_safe")), ("Families", lean("Signed","signed_safe")),
                         ("Loop", lean("Balanced","balanced_unsafe"))])])
    pdf.save()
    return stream.getvalue(), links

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="Compare to the committed PDF without writing")
    cli.add_argument("--fonts", type=Path, help="Use a local copy of the pinned DejaVu 2.37 zip")
    args = cli.parse_args()
    os.environ["SOURCE_DATE_EPOCH"] = "1797033600"  # 2026-12-12, UTC
    fonts(args.fonts)
    data, links = compose()
    reader = PdfReader(BytesIO(data), strict=True)
    if len(reader.pages) != 4:
        raise ValueError("Expected exactly four pages")
    actual = []
    for page, key in zip(reader.pages, [TITLE, "fresh variable", "type tables", "Swapping"], strict=True):
        text = page.extract_text()
        if key not in text or "\ufffd" in text or len(text) < 900:
            raise ValueError(f"Text check failed for {key}")
        for ref in page["/Annots"]:
            obj = ref.get_object()
            uri = obj["/A"]["/URI"]
            if not uri.startswith((LOCAL, DAVID, ORDINARY, TLCA)):
                raise ValueError(f"Unexpected link {uri}")
            actual.append(uri)
    if actual != links or len(links) < 16:
        raise ValueError("Missing or reordered PDF references")
    if args.check:
        if data != OUT.read_bytes():
            raise SystemExit("PDF differs. Rebuild with python3 paper/build.py")
    else:
        OUT.parent.mkdir(parents=True, exist_ok=True)
        OUT.write_bytes(data)
    print(f"PASS  4 pages, {len(links)} links, SHA-256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
