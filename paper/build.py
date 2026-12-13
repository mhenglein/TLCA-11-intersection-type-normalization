"""Build the unified paper for TLCA problem 11.

The builder is deliberately self-contained. It uses the repository's pinned
font archive and links every formal claim to the checked source revision.
"""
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
OUT = ROOT / "output/pdf/tlca11-safety.pdf"
REV = "7c6483a8b478babbb46e50572d80ad85b211a01f"
LOCAL = f"https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/{REV}/"
TLCA = "https://tlca.di.unito.it/opltlca/problem11.pdf"
DAVID = "https://arxiv.org/pdf/0905.1032#page=13"
DR = "https://github.com/mrhaandi/lambda-cap/blob/3b08f0d5d693355b967d26f7560890da0304588c/MainResult.v#L19-L51"
SSTS = "https://github.com/uds-psl/coq-library-undecidability/blob/11c41e0637f0c5219ad1c4c92d11609b7e072c31/theories/StringRewriting/"
EGZ = "https://arxiv.org/pdf/0902.4723#page=10"
FONT_URL = "https://github.com/dejavu-fonts/dejavu-fonts/releases/download/version_2_37/dejavu-fonts-ttf-2.37.zip"
FONT_HASH = "7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a"
W, H = A4
L, R = 49, W - 49
INK, SEA, GREY, FAINT, TINT = map(HexColor, ["#172943", "#006960", "#40576A", "#BFCFD3", "#EEF6F4"])
TITLE = "Safety of equations on intersection types"
PAGES = 8
DATE = "13 December 2026"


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


def width(text, font, size):
    return pdfmetrics.stringWidth(text, font, size)


class Page:
    def __init__(self, pdf, number, topic, title, links):
        self.pdf, self.number, self.links = pdf, number, links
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
        font, size, line = (("Sans", 12.0, 16.4) if lead else ("Text", 10.75, 14.7))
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

    def table(self, rows, widths, *, header=True, size=9.8):
        x0, row_h = L, 19
        for ri, row in enumerate(rows):
            x = x0
            if header and ri == 0:
                self.pdf.setFillColor(TINT)
                self.pdf.rect(L, H-self.y-14, R-L, row_h, fill=1, stroke=0)
            for cell, col_w in zip(row, widths, strict=True):
                align = "left" if cell == row[0] or ri == 0 else "center"
                self.put(x if align == "left" else x + col_w/2, self.y, cell,
                         "Bold" if ri == 0 else "Sans", size,
                         SEA if ri == 0 else INK, align)
                x += col_w
            self.y += row_h
        self.y += 5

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
        self.put(L, 811, f"{DATE}     /     TLCA 11 project     /     AI-assisted research and formalization", "Sans", 8.6, GREY)
        self.put(R, 811, f"{self.number}   /   {PAGES}", "Bold", 9, INK, "right")
        self.pdf.showPage()


def finish(p, rows):
    p.finish(rows)


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=1, lang="en")
    pdf.setCreator("TLCA 11 project / paper/build.py")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 11 project")
    pdf.setSubject("Strong normalization for finite equations on intersection types")

    # Page 1
    p = Page(pdf, 1, "Main result", TITLE, links)
    p.para("The safety question in TLCA problem 11 is undecidable. No total algorithm can decide whether every term typable with a finite set of fixed intersection-type equations strongly normalizes. This already holds for one equation of the form T = T ∩ U, where T and U are finite types computed from the input.", lead=True)
    p.heading("The exact setting")
    p.para("We read the source in Curry-style system D. Terms are pure untyped lambda terms, including open terms. Types are finite binary trees over atoms, arrows and intersections. Contexts assign one type to each variable. The rules are lookup, arrow introduction and elimination, intersection introduction on one unchanged term, and both intersection projections.")
    p.para("An equation changes only the result type of a derivation. Conversion uses the least congruence generated by E, with closure in both constructors. Atoms are fixed. There is no universal type, no subtyping preorder, and no substitution of arbitrary types into an equation. Reduction may occur in either child of an application and under an abstraction.")
    p.heading("The theorem")
    p.math("SSTS01(R)  ⇔  not Safe(reduce R)",
           "reduce R = { Tᵣ = Tᵣ ∩ Uᵣ }", highlight=True, size=13.0)
    p.para("Here R is a finite list of two-letter word-rewrite rules. The construction reduce is total and computable. SSTS01 asks whether a nonempty block of zeros reaches the same-length block of ones. Its undecidability is the only external lower-bound theorem used here. The table compiler and both directions of the equivalence are checked in Lean.")
    p.heading("What is proved along the way")
    p.para("We give an exact but infinitary type-table criterion for any finite E. We give a computable certificate test placing safety in Π⁰₂. We show that every failure has a closed normal function whose call on the identity has a three-step path to the identity. We also verify the printed two-equation example as safe and exhibit a balanced equation that types a loop.")
    p.para("The paper separates semantic characterization, finite certificates, positive models and the undecidability reduction. The formal links use commit 7c6483a8b478babbb46e50572d80ad85b211a01f.")
    finish(p, [("Source", [("Original question", TLCA), ("Conventions", core("Rules", "Has")), ("Strong normalization", core("Rules", "Safe"))]),
               ("Lean", [("Reduction", lean("SSTS/Reduction", "reduction")), ("Answer reversal", lean("SSTS/Reduction", "reverse_correct")), ("Finite contexts", core("Rules", "finite_iff"))])])

    # Page 2
    p = Page(pdf, 2, "Finite certificates", "A terminating certificate for each proof", links)
    p.para("The lower bound does not rely on a hidden bounded search. For each proposed typing proof, we can check the proof and independently inspect all beta paths of one exact length. This gives a precise arithmetical upper bound before the reduction settles undecidability.")
    p.heading("Packets and the depth predicate")
    p.para("A packet p contains a finite equation list, a finite context, a term, a type and a proposed derivation. Let R(E,p,k) hold when the proposed derivation is invalid or the term has no beta-reduction path of exactly k steps. The check is finite for fixed E, p and k.")
    p.math("E is safe  ⇔  for every packet p, some k ≥ 0 satisfies R(E,p,k).", highlight=True, size=12.4)
    p.para("The forward implication chooses a bound for each valid typing. Invalid packets pass at k = 0. For the reverse implication, every typing supplies a valid packet, and the chosen k forbids paths of that length. A path longer than k has a prefix of length k, so no infinite path exists.")
    p.heading("Why the checks are effective")
    p.para("A typing certificate is a finite tree. Variable, lambda and application nodes carry exactly the data needed by the assignment rules. An intersection node checks both premises on the same term. A conversion node stores an equality certificate. Equality leaves test membership in E or reflexivity, while symmetry, transitivity and congruence descend into finite subtrees. Soundness and completeness follow by induction on the two trees.")
    p.para("The immediate reducts of a term form a finite list. A variable has none. A lambda lifts body reducts. An application reduces either child and also contracts the root when its function is a lambda. Define D(0,M) as false and D(k+1,M) as the conjunction of D(k,N) over all immediate reducts N. Induction gives the exact absence of a path of length k.")
    p.heading("Worked packet")
    p.math("I = λx.x       δ = λx.x x       Ω = δ δ       M = (λu.I) Ω")
    p.para("For E = {o = o → o}, conversion gives x both o and o → o. Thus δ and Ω are typable. The term M has a root step to I and also has a step inside Ω that returns M. Every depth k is reached by choosing the inner loop k times. The packet certificate therefore fails every depth test, while the normal term I succeeds at k = 1.")
    p.para("A standard prefix code for finite constructors turns E and p into natural numbers. The predicate R is computable, so safety is in Π⁰₂. This is an upper bound on the decision problem, not a decision procedure. The reduction on pages 6 through 8 proves that no total decision procedure exists.")
    finish(p, [("Lean", [("Packet equivalence", core("Effective", "finite_test_iff")), ("Proof checker", core("Certificates", "derivation_iff")), ("Reduction depth", core("Depth", "strong_iff"))]),
               ("Controls", [("Loop packet", core("Effective", "loop_control")), ("Finite paths", core("Effective", "finite_controls"))])])

    # Page 3
    p = Page(pdf, 3, "Semantic criterion", "Two type tables must agree", links)
    p.para("The most direct characterization compares all typings of the same normal syntax with and without equations. A table X maps each context of types to the set of result types attainable for one term. Let cl close a set under binary intersections, both projections and conversion.")
    p.math("Pᵢ(g) = cl { g(i) }",
           "L(X)(g) = cl { a → b  |  b ∈ X(a :: g) }",
           "(X · Y)(g) = cl { b  |  a → b ∈ X(g) and a ∈ Y(g) }")
    p.para("The first table is evaluated with E and the second with no equations. The operations are exact for variables, abstractions and applications. A contact means that the left table has a common arrow and argument type in one context. A relation between tables preserves projections, abstraction and every contact.")
    p.heading("The unrestricted criterion")
    p.para("Every E-typable term strongly normalizes if and only if there is a relation R on tables with three properties. Each projection table relates to itself. Related tables stay related under L. Whenever X relates to Y and X contacts U, the ordinary tables Y and V contact as well, and the resulting products remain related. This is an exact simulation criterion for arbitrary finite E.")
    p.para("The forward proof is structural induction on a left typing. The contact clause supplies an ordinary application match, and ordinary typability implies strong normalization. For the reverse proof, relate the two tables of each single term. If a left contact types an application, safety gives strong normalization. Ordinary completeness then supplies the right contact. The inverse-substitution lemma handles multiple demands on one variable without decomposing equated arrows.")
    p.heading("A single normal function and identity")
    p.para("A sharper test uses one common construction. A head is a projection Pᵢ or a product of a head with a full table at the same arity. A full table is a head or L of a full table at the next arity. At arity zero these constructions describe exactly closed beta-normal terms F.")
    p.math("If D → (o → o) ∈ X, then some c → d ∈ Y has c ∈ J.", highlight=True, size=11.8)
    p.para("Here X is the construction evaluated with E, Y is the same construction without equations, D is a nonempty intersection of types (a → b) → (a → b), and J = L(P₀) is the ordinary table of the identity. The condition holds for every finite construction and is equivalent to safety. It is exact and infinite. It does not imply a finite search because normal syntax remains unbounded.")
    finish(p, [("Lean", [("Table operations", lean("Tables", "table_app")), ("Exact criterion", lean("Identity", "tlca11")), ("Ordinary completeness", lean("Complete", "ordinary_iff"))]),
               ("Details", [("Simulation", lean("Simulation", "simulation_iff")), ("Witness table", lean("Witness", "worked_table"))])])

    # Page 4
    p = Page(pdf, 4, "Sharp witness", "One call captures every failure", links)
    p.para("The exact criterion can be reduced to a single call. Let I = λx.x, K = λu.I and δ = λx.x x. For any term M, close its free variables under fresh lambdas and call the result N. Put U = K N. A fresh variable can delay every application in U without changing its syntax below the new head.")
    p.heading("The guarded construction")
    p.math("G(x) = x                 G(λx.P) = λx.G(P)",
           "G(P Q) = z G(P) G(Q)", highlight=True, size=12.2)
    p.para("Rename bound variables to avoid capture and define F = λz.G(U). Every application in G(U) has the variable z at its head, so F is closed and beta-normal. If an original typing of M requests S from an application function, request S → S from z. Intersect all such requests, using (o → o) → (o → o) when none occur. Include both premises at intersection introduction. The finite derivation then gives F : D → (o → o), and I has every component of D in ordinary system D.")
    p.math("(λz.z K B) I  →  I K B′  →  K B′", "B = G(N),  B′ = B[I/z]")
    p.para("One branch discards B′ and reaches I. The other contracts the inserted identity calls under the lambdas and recovers K (δ δ), so it can loop. More generally, after the first step, contracting only inserted identities recovers U and then exposes every reduction of M inside K N. Thus strong normalization of the call implies strong normalization of M.")
    p.heading("Three steps are optimal")
    p.para("For a closed normal F, the first step of F I substitutes I into a normal body. Every redex then has head I. Contracting one such redex preserves all other choices, including redexes inside its argument and under an enclosing I. If a second step reaches a normal form, no competing redex existed. Hence a divergent call cannot have a normalizing path of length at most two. The construction above reaches I in three steps, so the bound is sharp.")
    p.para("This witness is independent of subject reduction in the extended system. It uses only the original finite typing derivation and the ordinary identity typing. The same construction also explains why the table criterion must compare one syntax on both sides.")
    finish(p, [("Lean", [("Guarded typing", core("Guard", "guarded")), ("Build probe", core("Guard", "make_probe")), ("Recover term", core("Guard", "single_reduces"))]),
               ("Sharpness", [("Three-step criterion", core("", "finite_three_iff")), ("Two-step bound", core("Optimal", "two_steps_force_strong")), ("Boundary", lean("Boundary", "different_argument"))])])

    # Page 5
    p = Page(pdf, 5, "Examples", "Safe equations and a balanced failure", links)
    p.para("The source example is not positive or monotone in the simple sense. A reducibility-candidate model still proves it safe. The same construction extends to finite families and shows why occurrence counts alone are too weak.")
    p.heading("The printed pair")
    p.math("A = (B → A) ∩ (A → A)                 B = A → B", highlight=True, size=12.6)
    p.para("Interpret a type as a set of strongly normalizing terms closed under reduction, renaming and neutral expansion. An arrow maps every member of its domain into its codomain, even after renaming. Candidate sets have meets and joins. In the order that grows A and shrinks B, the map F(A,B) = (B → A, A → B) is increasing.")
    p.para("Intersect the upper bounds of all prefixed points to obtain the least fixed point (A,B). Swapping the components gives another fixed point. Leastness yields A ⊆ B. Therefore every function accepting B already accepts A, so A ⊆ (A → A). Restoring the extra conjunct does not change the interpretation. The fundamental substitution lemma then proves safety for every context and term.")
    p.heading("Signed pairs for finite systems")
    p.para("For a finite list of expressions Tᵢ, give each atom two names Aᵢ and Bᵢ. Read Tᵢ once with A at positive leaves and B at negative leaves, then swap the names to get the opposite reading. The arrow reverses the input inclusion, so the signed operator is monotone in the order that grows A and shrinks B. Its least fixed point satisfies Aᵢ ⊆ Bᵢ. An induction on Tᵢ sandwiches the all-A interpretation between the two sides. An optional extra all-A conjunct is therefore harmless. The printed pair is the instance T = x → x.")
    p.heading("Balanced counts do not suffice")
    p.math("a ∩ (a → (b → b)) = (a ∩ (a → b)) → b", highlight=True, size=11.8)
    p.para("Give x the type a ∩ (a → b). Then δ = λx.x x has the right-hand type. Convert it to the left-hand type, project a and a → (b → b), and apply δ to itself. The result has type b → b and reduces to itself. Both sides have the same ordered leaves, arrows, intersections and signed atom counts. The failure uses compound types on both sides.")
    p.para("These examples separate a checked sufficient pattern from the general decision problem. The candidate solution is semantic evidence of safety. The balanced equation is a checked negative control. Neither is used as a shortcut in the undecidability proof.")
    finish(p, [("Source", [("Printed example", DAVID), ("Original notation", TLCA), ("Candidate model", lean("Sound", "Models.safe"))]),
               ("Lean", [("Signed construction", lean("Signed", "signed_safe")), ("Printed pair", lean("Example", "printed_safe")), ("Loop control", lean("Balanced", "balanced_unsafe"))])])

    # Page 6
    p = Page(pdf, 6, "Lower bound", "A finite table for a rewrite problem", links)
    p.para("We reduce the following finite word problem. An input R is a finite list of rules ab → cd on pairs of natural numbers. A rule may replace an adjacent pair inside any word. SSTS01 asks whether some word 0^(k+1) reaches 1^(k+1) for some k ≥ 0. The cited formal library proves this predicate undecidable.")
    p.heading("Programs and demands")
    p.para("A program is a finite list of Grow and Move instructions ending in Stop. Every test reads the same program. A demand (r,A) pushes a marker of role r at index zero and asks for label A. Grow chooses a row for its label and checks the suffix on every demand in that row. Move checks a role at a named marker and then checks the suffix at its child label. Stop accepts a listed label. Bundles are nonempty, and one fixed marker slot covers each role used by Move.")
    p.heading("The length gadget")
    p.para("Start with demands (D,P) and (D,Z), where P marks the first word position and Z is a guard. Use roles L, R and D. The two Grow slots have the following rows.")
    p.table([("Parent", "First P", "Other M", "Guard Z"),
             ("Expand", "(R,M)", "(D,M)", "(L,P) and (D,Z)"),
             ("Start", "(D,0)", "(D,0)", "(D,G)")], [118, 122, 122, 135])
    p.para("After k expansions there are k+1 positions P,M,...,M and a guard Z. Expansion copies the guard into a new first position. Its old edge markers see D, while the new marker sees L on the first position and R on the next one. Thus each adjacent pair has a private edge marker. Start gives every position zero and the guard G. Since no Move or Stop accepts Z, every successful program must choose a finite length and then Start.")
    p.heading("Compile each rewrite rule")
    p.math("(L,c,a)             (R,d,b)             (D,x,x)             (D,G,G)", size=12.2)
    p.para("For each rule ab → cd add one Move slot with these rows, where x ranges over zero, one and every right-hand letter. The G row forces the chosen marker to have role D and forbids fixed L and R. An all-D move leaves the word unchanged and can be dropped. Any remaining move chooses one edge and forces exactly one rewrite. Stop accepts G and one. Therefore a successful program decodes to a rewrite run.")
    p.para("Conversely, expand to the length of a successful run, use Start, select the rule slot and the edge marker for each rewrite, then Stop. The alphabet includes every reachable letter by induction. The compiler uses only finite list folds and fixed constructors, so it is a total computable map.")
    finish(p, [("Source", [("SSTS01 definition", SSTS+"SSTS.v#L23-L38"), ("Undecidability", SSTS+"SSTS_undec.v#L19-L25"), ("Parallel tables", DR)]),
               ("Lean", [("Finite source map", lean("SSTS/Source", "covered")), ("Columns", lean("SSTS/Columns", "cell_succ")), ("Growth", lean("SSTS/Growth", "start_build"))])])

    # Page 7
    p = Page(pdf, 7, "Table reduction", "One equation recognizes a program", links)
    p.para("The table compiler turns one program into two finite types. T checks its instructions symbolically. U replaces fixed markers by robust values and gives each operator an ordinary behavior. The equation T = T ∩ U is unsafe exactly when one program passes both views.", gap=2)
    p.heading("The two types")
    p.para("Use fresh atoms for roles and labels. A demand bundle is the intersection of r → A over its entries. The final result is the initial bundle. Stop contributes its label, Grow contributes child bundle → A, and Move contributes r → B → A. Curry the slots in a fixed order to obtain T.", gap=2)
    p.math("K = ((Y → H) → H) ∩ ((Y → N) → N)",
           "W = (Y → H → H) ∩ ((H → N) → H → N) ∩ (Y → N → N)", size=11.7)
    p.para("For U, replace a marker by Y, Stop by H, Grow by K and Move by W. The result is Y → N. The types N, H and Y are finite trees. A closed program supplies the slot values and an identity marker. A successful symbolic program reduces under ordinary values to δ, and the equation supplies a term that can be applied to itself. This proves shared program implies unsafety.", gap=2)
    p.heading("Why the converse is nontrivial")
    p.para("A free variable can satisfy a symbolic demand without representing a real instruction. Interpret N as inert terms, meaning terms typable at every ordinary type with a context chosen separately. Atoms, meets and arrows form a model of strongly normalizing terms. A slot in a symbolic world is realized by any real member of its value set. Robust terms stay strongly normalizing under every such realization and label-preserving renaming.", gap=2)
    p.para("Role and label proof trees admit ordinary variable spines, matching markers, the three table operators and a backwards head beta step with a robust argument. Induction sends role trees to Y and label trees to H. Robustness, plain heads, renaming and head expansion lift through arrows and meets, so a valid equation is safe.", gap=2)
    p.heading("Extract one program")
    p.para("Assume T has a realization that is not in U. Apply the T term to fresh slot indices and use the same active realization for every initial demand. Induct on one label tree. A plain head cannot be active. A backwards head step is unique and common to every tree, and its target stays active. Otherwise the head index determines Stop, Grow or Move. Stop finishes. Grow uses K to choose an active Y input and recurses. Move uses W to force an active marker and child, then recurses on both.", gap=2)
    p.para("Coverage maps each old operator and marker index to one fixed slot. New markers map to their binders. The extracted instructions form one shared finite program. If none exists, T implies U in every model, so the equation is safe. This proves the covered-table equivalence for all conversions, including conversions inside arrows.", gap=2)
    finish(p, [("Lean", [("Slot compiler", lean("Trace/Tables", "equations")), ("Program typing", lean("Trace/Compile", "program_typed")), ("Unsafe run", lean("Trace/Run", "accepted_unsafe"))]),
               ("Converse", [("Extraction", lean("Extract/Program", "extract")), ("Model soundness", lean("Marker/Sound", "Valid.safe")), ("Equivalence", lean("Extract/Equivalence", "safe_iff_no_program"))])])

    # Page 8
    p = Page(pdf, 8, "Conclusion", "The decision problem is settled", links)
    p.para("For each finite rewrite system R, the compiler produces one equation set reduce R. The source theorem says SSTS01(R) is undecidable. The checked table lemma says the compiled equation is unsafe exactly when its table admits one shared program. The source reduction says that happens exactly when SSTS01(R) holds.", lead=True)
    p.math("SSTS01(R)  ⇔  Accepts(instanceOf R)",
           "Accepts(instanceOf R)  ⇔  not Safe(reduce R)",
           "SSTS01(R)  ⇔  not FiniteSafe(reduce R)", highlight=True, size=12.0)
    p.heading("Transfer to any proposed algorithm")
    p.para("Suppose a total Boolean algorithm decides safety for finite equation lists. Compute reduce R, call the algorithm and negate its answer. The finite-context bridge identifies FiniteSafe with safety for arbitrary contexts. The result would decide SSTS01, contradicting the cited external theorem. Since reduce R has length one, undecidability already holds for singleton equations T = T ∩ U.")
    p.heading("What the formal check does and does not cover")
    p.para("Lean checks the finite table operations, the symbolic model, program typing, extraction, both directions of the covered-table lemma, the finite source compiler, the rewrite encoding, the singleton map and the answer reversal. The construction's computability is ordinary finite-list mathematics. The external SSTS01 undecidability theorem is cited, not imported as an axiom. No machine model of computability is claimed inside Lean.")
    p.para("The certificate theorem gives the independent upper bound safety ∈ Π⁰₂. We make no stronger arithmetical-complexity claim. The signed candidate model proves the printed pair safe, and the balanced control supplies a negative example. These results are separate from the lower bound and use the same fixed system D.")
    p.heading("Reproduce the paper and proof")
    p.para("Use Python 3.12 with the requirements in paper/requirements.txt. From the repository root run python3.12 paper/build.py --check with the pinned font archive when offline. The formal reduction uses Lean 4.33.1 and the standalone check script. The source revision linked throughout is 7c6483a8b478babbb46e50572d80ad85b211a01f.")
    p.para("This paper is an AI-assisted research artifact. It records the exact source interpretation, the checked result and its limits. It does not claim peer review, acceptance by the TLCA list or priority over other work.")
    finish(p, [("Theorem", [("Reduction", lean("SSTS/Reduction", "reduction")), ("Singleton", lean("SSTS/Reduction", "single")), ("Correct answer", lean("SSTS/Reduction", "reverse_correct"))]),
               ("Context", [("Original problem", TLCA), ("Source theorem", SSTS+"SSTS_undec.v#L19-L25"), ("Related first-order result", EGZ)])])

    pdf.save()
    return stream.getvalue(), links


def check_pdf(data, links):
    reader = PdfReader(BytesIO(data), strict=True)
    if len(reader.pages) != PAGES:
        raise ValueError(f"Expected {PAGES} pages")
    actual = []
    keys = [TITLE, "terminating certificate", "Two type tables", "One call captures",
            "balanced failure", "rewrite problem", "shared program", "decision problem is settled"]
    for page, key in zip(reader.pages, keys, strict=True):
        text = page.extract_text()
        if key not in text or "\ufffd" in text or len(text) < 900:
            raise ValueError("Text check failed for " + key)
        actual.extend(ref.get_object()["/A"]["/URI"] for ref in page["/Annots"])
    if actual != links:
        raise ValueError(f"Annotation order mismatch {len(actual)} {len(links)}")
    return reader


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fonts", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    os.environ["SOURCE_DATE_EPOCH"] = "1797120000"
    fonts(args.fonts)
    data, links = compose()
    check_pdf(data, links)
    if args.check:
        if data != OUT.read_bytes():
            raise SystemExit("Rebuild with python3 paper/build.py")
    else:
        OUT.write_bytes(data)
    print(f"PASS  {PAGES} pages, {len(links)} links, SHA-256 {sha256(data).hexdigest()}")
