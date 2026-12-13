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
LOCAL = "https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/fbd20c752275cbb462a7147eff23ade5dc9c937d/"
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


def core(unit, name):
    suffix = "/" + unit if unit else ""
    return source("standalone/OneRedex" + suffix + ".lean", name)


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
        font, size, line = ("Sans", 12.25, 17.4) if lead else ("Text", 11.2, 15.7 if self.number == 3 else 16.2)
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

    def fork(self):
        """Both reductions start at precisely the same subterm K B′."""
        y = self.y + 2
        shape = self.pdf
        shape.setFillColor(TINT)
        shape.rect(L, H-y-85, R-L, 100, fill=1, stroke=0)
        self.put(W/2, y+6, "(λz.z K B) I    →    I K B′    →    K B′", "Sans", 13.5, INK, "center")
        point = W/2 + width("(λz.z K B) I    →    I K B′    →    ", "Sans", 13.5)/2
        shape.setStrokeColor(SEA)
        shape.setLineWidth(1.05)
        for dest, caption, formula in [(L+115, "Discard B′   ·   1 step", "I"),
                                      (R-126, "Reduce inside B′   ·   3 steps", "K (δ δ)  →  K (δ δ)  →  …")]:
            path = shape.beginPath()
            path.moveTo(point, H-y-12)
            path.lineTo(point, H-y-19)
            path.lineTo(dest, H-y-19)
            path.lineTo(dest, H-y-34)
            shape.drawPath(path)
            for dx in (-3.2, 3.2):
                shape.line(dest+dx, H-y-30, dest, H-y-34)
            self.put(dest, y+48, caption, "Bold", 9.75, SEA, "center")
            self.put(dest, y+69, formula, "Sans", 13.0, INK, "center")
        self.y = y + 105

    def finish(self, rows, *, date="12 December 2026", pages=4):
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
        self.put(L, 811, f"{date}     /     TLCA 11 project     /     AI-assisted research and formalization", "Sans", 8.6, GREY)
        self.put(R, 811, f"{self.number}   /   {pages}", "Bold", 9, INK, "right")
        self.pdf.showPage()


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=1, lang="en")
    pdf.setCreator("TLCA 11 project / paper/build.py")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 11 project")
    pdf.setSubject("A condition on type equations for strong normalization in system D")

    p = Page(pdf, 1, "The result", TITLE, links)
    p.para("If the equations let any typed term run forever, they let a closed, "
           "normal function do so on the identity. The very same call can return "
           "the identity in three steps. Three is the shortest possible exit.", lead=True)

    p.heading("One call, two choices")
    p.para("Let I = λx.x, K = λu.I and δ = λx.x x. The term δ δ reduces to itself. "
           "To hide that loop, set H = λx.z x x and B = z H H. Every application "
           "in B has a variable at its head. Only the outer call below is a redex, "
           "a place where β-reduction can start. Write B′ = B[I/z], replacing z by I.")
    p.fork()
    p.para("On the right, reduce both I x calls under the lambdas in B′, then "
           "I δ. This recovers δ δ. On the left, K discards the argument. "
           "Strong normalization requires every reduction sequence to end, "
           "including those inside discarded arguments.")

    p.heading("The question and our conventions")
    p.para("TLCA problem 11 asks which finite sets E of type equations are safe. "
           "Safety means that every typable term in every finite context strongly "
           "normalizes. Use Curry-style system D on pure lambda terms, with atoms, "
           "arrows and binary intersections. Use lookup, arrow introduction and "
           "elimination, intersection introduction on the same term, and both "
           "projections. There is no universal type.")
    p.para("Conversion replaces a result type by any type equal in the least "
           "congruence generated by E. Atoms are fixed. We add neither substitution "
           "instances of the equations nor a subtyping rule.")

    p.heading("Theorem 1   /   A sharp restriction")
    p.para("Fix an atom o. E is safe if and only if the following holds for every "
           "closed β-normal F. If F I has type o → o under E and has a three-step "
           "path to I, then F I strongly normalizes. For normal F, any path from F I to "
           "any normal form in at most two steps already forces strong normalization.")
    p.para("The type criterion on page 3 is exact and infinite. It gives no algorithm.")
    p.finish([("Question", [("Urzyczyn, TLCA problem 11", TLCA), ("Rules", core("Rules","Has")),
                             ("Congruence", core("Rules","Equal")), ("Full reduction", core("Terms","Step"))]),
              ("Lean", [("Finite contexts", core("Rules","finite_iff")), ("Theorem 1", core("","finite_three_iff")),
                         ("Sharp witness", core("","sharp_example")), ("Lower bound", core("Optimal","two_steps_force_strong"))])])

    p = Page(pdf, 2, "The proof", "How to hide any computation", links)
    p.para("Take any E-typing of M. Bind all free variables to obtain a closed "
           "term N. The typing extends by arrow introduction. Any infinite reduction "
           "of M persists under the new lambdas. Put U = K N. Since K ignores N, "
           "we can type U at A = o → o whatever the type of N.")

    p.heading("One fresh variable delays every application")
    p.para("Use the same fresh variable z throughout, renaming binders to avoid "
           "capture. Read applications from the left.")
    p.math("G(x) = x                 G(λx.P) = λx.G(P)",
           "G(P Q) = z G(P) G(Q)", highlight=True)
    p.para("All applications now have head z. Hence F = λz.G(U) is closed and "
           "normal. As G(K) = K, page 1 gives the three steps with B = G(N). "
           "Alternatively, after the first step, contract just the inserted identity "
           "calls, innermost first. Induction on U gives back U. We can now reduce N "
           "inside K N, so strong normalization of F I implies that of M.")

    p.heading("Why one declaration for z works")
    p.para("At each application rule let S be the arrow type of its function. "
           "To pass that function through z unchanged, request S → S. Take one "
           "intersection D of all requests in the finite derivation, using A → A "
           "if there are none. At each use, project just the component needed.")
    p.para("At intersection introduction, include requests from both premises. "
           "Both type the same G(P) because G depends only on syntax. Weakening "
           "under a binder keeps z available. Conversion reuses the original "
           "equality. Thus F has type D → A. The identity has every component "
           "of D without equations, so F I has type A.")
    p.para("This proves the hard direction. For the converse, safety applies to "
           "each such call directly. Neither direction needs subject reduction.")

    p.heading("Why two steps can never suffice for a divergent call")
    p.para("For normal F, either F I is normal or its only first step substitutes "
           "I into a normal body. Every redex then present has form I V. Contracting "
           "one preserves every other one. Disjoint calls are untouched, calls in V "
           "survive, and an enclosing call still has head I. If the second step "
           "finishes, there was no competing choice. All paths therefore finish. "
           "This needs no typing or closedness. Page 1 attains three, and o = o → o on page 3 makes that example typable.")
    p.finish([("Lean", [("Close M", core("Guard","close_term")), ("Normality", core("Guard","guard_normal")),
                         ("Typing", core("Guard","guarded")), ("Recover U", core("Guard","single_reduces"))]),
              ("Checks", [("Build F", core("Guard","make_probe")), ("Exact length", core("","sharp_probe")),
                         ("Two steps", core("","two_example")), ("Change I", lean("Boundary","different_argument")),
                         ("Drop normality", lean("Boundary","nonnormal_head"))])])

    p = Page(pdf, 3, "The criterion", "What the type tables must agree on", links)
    p.para("X(g) is a set of types in context g. Write cl for closure under pairing, "
           "projection and conversion, and a :: g for adding a first declaration.")
    p.math("Pᵢ(g) = cl { g(i) }",
           "L(X)(g) = cl { a → b  |  b ∈ X(a :: g) }",
           "(X · Y)(g) = cl { b  |  some a has a → b ∈ X(g) and a ∈ Y(g) }")
    p.para("At arity k a head is Pᵢ (0 ≤ i < k) or a product head · full at k. A full "
           "table is a head or L of a full table at arity k + 1.")
    p.heading("Theorem 2   /   An exact condition on E")
    p.para("Take any finite tree of these rules giving a full table at arity zero. "
           "Evaluate that same tree with E for X and without equations for Y. Read "
           "all tables at the empty context. Let J be L(P₀) without equations, "
           "the set of types of I. E is safe iff the following holds for every tree.")
    p.math("If D → A ∈ X, then some c → d ∈ Y has c ∈ J.", highlight=True)
    p.para("Fix A = o → o. D ranges over nonempty finite intersections of types "
           "(a→b)→(a→b). For example, L(L(P₀)) represents λz.I. Bind x at o to get A. "
           "On the left bind z at D = A → A to obtain D → A. On the right bind z "
           "at A to obtain A → A. This matches because A belongs to J.")

    p.heading("Why the two evaluations must stay together")
    p.para("Strip final intersections and conversions from a typing. Lookup, "
           "abstraction and application give the operations above when cl restores "
           "those rules. Heads are variables with normal arguments. Thus arity zero "
           "gives exactly the closed normal forms. X and Y describe the same F.")
    p.para("If E is safe, the premise types F I under E. Hence it strongly normalizes "
           "and ordinary D types it. Reading back the application rule gives the match. "
           "Conversely, a match types F I in ordinary D, implying strong normalization. "
           "Page 2 constructs such an F satisfying the premise for every original typing.")
    p.heading("The cost of a single match")
    p.para("Fix E = {o = o → o}. Induction types every M at o, so page 2 gives "
           "the premise. A match implies M strongly normalizes. If it does, type M "
           "in ordinary D and repeat page 2 to get the same F and hence a match. "
           "This encodes arbitrary strong normalization in one tree. Deciding safety "
           "from E alone remains open here.")
    p.finish([("Lean", [("Operations", lean("Tables","table_app")), ("Same F", lean("Basis","Basis.realize")),
                         ("Match", lean("Basis","accepts_iff")), ("Theorem 2", lean("Identity","tlca11")),
                         ("Example", lean("Witness","worked_table"))]),
              ("Details", [("Ordinary D", lean("Complete","ordinary_iff")), ("Barenbaum et al., Cor. 4.1", ORDINARY),
                           ("One match", lean("Scope","individual_test")), ("Exact transfer", lean("Scope","probe_strong_iff"))])])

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
    p.heading("A sufficient pattern for finite systems")
    p.para("Given expressions Tᵢ, split each atom xᵢ into Aᵢ and Bᵢ. For the "
           "equation defining Aᵢ, take Tᵢ and use A names in positive positions "
           "and B names in negative ones, reversing signs at arrow inputs. Swap "
           "names to define Bᵢ. The same fixed point argument gives Aᵢ ⊆ Bᵢ. "
           "By induction on Tᵢ, using only A names gives a set between the two "
           "signed interpretations. The arrow case reverses the input inclusion. "
           "So we may intersect any first equation’s right side with this all-A "
           "version. Doing so for one expression x → x gives the printed pair.")
    p.heading("A small failure with balanced occurrence counts")
    p.math("a ∩ (a → (b → b)) = (a ∩ (a → b)) → b")
    p.para("Give x the type a ∩ (a → b). Then δ = λx.x x has the type on the "
           "right. Convert to the left and project both components. Now δ δ "
           "has type b → b and reduces to itself. Even the sign counts of each "
           "atom agree on the two sides. That balance alone cannot ensure safety.")
    p.finish([("Source", [("David and Nour, §6, item 1", DAVID), ("Model soundness", lean("Sound","Models.safe")), ("Inclusions", lean("Signed","sandwich"))]),
              ("Lean", [("Swap", lean("Signed","nestedVec")),
                         ("Printed pair", lean("Example","printed_safe")), ("Instance", lean("Example","Signed.printed_instance")), ("Families", lean("Signed","signed_safe")),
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
