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
REV = "db4b1f16cdc3ac84caa68fb96f97f51f14ac7b27"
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
TITLE = "Safety of equations on intersection types"
PAGES = 45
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

    p = Page(pdf, 1, "Main theorem", TITLE, links)
    p.para("Safety is Π⁰₂-complete. One finite list can express that a program halts on every input. Neither the safe nor the unsafe lists can be recognized by an algorithm, even one allowed to run forever on negative inputs.", lead=True)
    p.heading("What TLCA problem 11 asks")
    p.para("Which equations preserve strong normalization? We call a finite set E safe if every term typable in any finite context at any type admits only finite β-reductions. Steps are allowed under abstractions and in both children of an application. The source asks for a condition. Page 10 gives one. The algorithmic results above answer additional questions.")
    p.para("We use Curry-style system D on pure, possibly open lambda terms. Types are trees of atoms, arrows and binary intersections. Use lookup, arrow introduction and elimination, intersection introduction on the same term and both projections. Conversion changes the result type by the least congruence containing E. Atoms are fixed. We add no substitution instances, universal type or subtyping. Lists represent sets by membership.")
    p.heading("One equation in action")
    p.para("Write I = λx.x and δ = λx.x x. Take distinct atoms A, L, n. Arrows associate to the right. A single test asks for A after adding a marker of type L. A slot e already supplies A, so the closed term λe y.e passes the test.")
    p.math("N = n ∩ (n → n)       H = N → n       Y = (H → H) ∩ (N → N)",
           "T = A → L → A                    U = H → Y → N", highlight=True)
    p.para("The term has type T. Convert to T ∩ U and project U. Now supply δ at H and I at Y. The result V has type N and reduces to δ. Project n → n and n from the two copies of V. Thus V V has type n and reduces to δ δ, which contracts to itself.")
    p.heading("Why this scales")
    p.para("For a register program P on input x we build a finite table. All its tests must accept the same instruction sequence. T checks the sequence and U runs it as above. The crucial converse rules out every unintended divergent typing, including those using free variables. Pages 5 to 8 prove this for any covered table.")
    p.math("P accepts x    ⇔    the table succeeds    ⇔    { T = T ∩ U } is unsafe.", highlight=True, size=12.1)
    p.para("Start on page 35 for the exact bound and a worked example. Pages 2 to 4 treat the singleton reduction, pages 13 to 20 test cycles and growth, and pages 21 to 34 supply the tree and computation lemmas and a direct proof about recognizing failures.")
    finish(p, [("Source", [("Original question", TLCA), ("Assignment", core("Rules","Has")), ("Equality", core("Rules","Equal")), ("Finite contexts", core("Rules","finite_iff"))]),
               ("Lean", [("Table lemma", lean("Extract/Equivalence","safe_iff_no_program")), ("Register reduction", lean("Counter/Equivalence","safe_iff")), ("Safety", lean("Counter/Diagonal","no_singleton_recognizer")), ("Unsafety", lean("SNDiag/Conflict","no_unsafe_recognizer"))])])

    p = Page(pdf, 2, "The reduction", "One marker for each increment", links)
    p.para("A finite program has edges (p, operation, register, q). At location p take any enabled edge to q. Increment always works. Decrement requires a positive value. A zero test succeeds only at zero and leaves it unchanged. Start at 1 with x in register 0 and zero elsewhere. Acceptance means some finite path reaches 0. First double all old locations. Load x by a chain of x increments from empty registers into location 2. From odd location 2i+1 increment to the preceding odd location, using 2 as the exit from 1. Start at 2x−1 for x positive, otherwise at 2.")
    p.heading("The table language")
    p.para("A table lists slots and a nonempty bundle of demands. Each demand (r,A) pushes a marker of role r at index zero, shifting older indices up one, and asks for label A. A trace is a list of Grow or Move instructions followed by Stop. Each names a slot index. All demands use exactly the same trace, but each may choose a different row in the named slot.")
    p.para("At A, Stop accepts a listed A. Grow chooses a row (bundle,A) and checks the rest on every demand of the bundle. Move also names a marker index j. Choose a row (r,B,A), require role r at j and check the rest at B without a push. Slot rows are nonempty. Coverage means a fixed marker slot exists for every role used by Move.")
    p.heading("The simulation")
    p.para("Use fixed markers of roles 0, 1 and 2. A column records one marker index across all tests. Start with two demands of role 0, one for the starting control label and one for a guard. There is one slot per edge. Require the edge’s source control label and change it to its target. The guard persists. Use disjoint labels for control locations, guard, spent units and live units of each mentioned register. The value of r is its number of live units.")
    p.para("Increment r uses Grow. Push role 1 on control. Split the guard into guard with role 0 and a new live r with role 2. On all old units keep the label and push role 0. Hence each new column has a unique 2, in its own unit. Future units inherit all old columns from the guard.")
    p.para("After two increments, read control, guard, old unit and new unit in that order.")
    p.math("Old marker    (1, 0, 2, 0)                     New marker    (1, 0, 0, 2)", highlight=True, size=11.5)
    p.para("Decrement r uses Move. Require 1 on control and 0 on the guard. This excludes every uniform column. The chosen column has a unique 2, where only a live r may pass and must become spent. All other units require 0 and keep their labels. Zero test r uses Move with role 0 throughout and omits every live r row. The fixed zero marker always works when r is empty.")
    p.para("Stop accepts only control 0, guard and unit labels. These rules exhaust the slots. The invariant above proves by induction that a successful trace gives a run. Conversely choose the corresponding edge each time, choosing any live unit for a decrement, then Stop. With just one input unit, two successive decrements cannot succeed. With two they can.")
    finish(p, [("Lean", [("Machine", lean("Counter/Machine","Runs")), ("Input", lean("Counter/Table","boot_iff")), ("Slots", lean("Counter/Table","instruction")), ("All demands", lean("Counter/Columns","Scene"))]),
               ("Checks", [("Encode", lean("Counter/Equivalence","encode")), ("Decode", lean("Counter/Equivalence","decode")), ("One equation", lean("Counter/Equivalence","singleton")), ("Controls", lean("Counter/Controls","controls"))])])

    p = Page(pdf, 3, "Effectivity", "One program on its own code", links)
    p.para("Write E(P,x) for the singleton produced on page 2 and code(·) for a number coding finite syntax. Suppose R recognizes safety on singleton codes. On input i first compute the code of E(P,i) when i = code(P), then run R. Call this finite program Q. At j = code(Q) we obtain")
    p.math("Q accepts j   ⇔   R accepts code(E(Q,j))   ⇔   E(Q,j) is safe",
           "⇔   Q does not accept j.", highlight=True)
    p.para("This is impossible. All queries here are valid. We justify both the numerical operation and the existence of Q below. Lean proves this contradiction for the specified register model without importing any undecidability theorem.")
    p.heading("The numerical operation is primitive recursive")
    p.para("Pair a,b as 1 + (a+b)² + a. The square root of the predecessor, rounded down, gives a+b. Subtract its square to get a and then recover b. Use zero for the empty list and pairs for cons. Tag increment, decrement and zero by 0,1,2. An edge is a right-nested tuple. A type pairs a tag 0,1,2 for atom, arrow or meet with its index or pair of children. A theory lists pairs of types. These codes are injective.")
    p.para("Use constants, projections, successor and bounded iteration with an index, accumulator and original inputs. Addition, multiplication, predecessor, subtraction truncated at zero and branching follow by iteration. Track the integer square root by increasing it when the next square fits. A list fold carries the remaining list and result for as many iterations as the original list code. Each tail is smaller. Freeze on empty. Reverse for right folds. On valid codes, the loader, row maps, filtering, intersections and two arrow chains of pages 2 and 5 are exactly such operations. On other numbers the same bounded loops still finish.")
    p.heading("The register implementation")
    p.para("A block occupies a fresh interval of source locations. In any program with exactly its outgoing edges there, acceptance at entry equals acceptance at exit in the resulting state. Disjoint consecutive blocks compose. Clear by decrementing until zero. To copy, clear target and temporary, drain the source into both, then drain the temporary back. Paired decrement and zero edges force each choice.")
    p.para("Read arguments below a boundary k. Return the result at k, preserving all lower registers. Literals, projections and successor use the blocks above. For iteration put the seed at k, count at k+1 and index zero at k+2. Decrement the count, evaluate the body at k+3 on the accumulator, index and old inputs, copy back and increment the index. Repeat until zero. Induction gives the specified iterate, including the empty loop.")
    p.para("Read input at 0 and other parameters at 1. Return at 2. Choose m above all registers used by this block of width w. In the next program shift positive locations by w, fixing 0. Map register 0 to 2 and i+1 to m+3+i, still zero. Projection commutes with every update, so both directions hold even for branching programs.")
    finish(p, [("Coding", [("Pair", lean("Counter/Arithmetic","root_link")), ("Fold", lean("Counter/ListCode","fold_left")), ("Print", lean("Counter/Compile","compile")), ("Diagonal input", lean("Counter/Compile","diagonal"))]),
               ("Lean", [("Blocks", lean("Counter/Blocks","Real")), ("Iteration", lean("Counter/BlocksExpr","body_run")), ("Precompose", lean("Counter/BlocksExit","precompose")), ("Contradiction", lean("Counter/Diagonal","impossible"))])])

    p = Page(pdf, 4, "Complexity", "Which failures can we recognize?", links)
    p.heading("Why registers suffice")
    p.para("Enumerate finite runs to recognize register acceptance. Conversely keep the current tape symbol in finite control and the two sides in stacks of nonzero digits. Push by multiplying by the base and adding a digit. Pop by division with remainder. Empty gives blank. Use unit transfers, a spare register and finite control. Load unary input by decrementing its register. This simulation and the hierarchy interpretation are ordinary arguments.")
    p.heading("A decidable family with an exact bound")
    p.para("Let C consist of the literal singleton lists printed from covered tables. Recover the number of slots from U. Only the last arrow ends in the meet N. Earlier domains Y, H, K or W identify the slot kinds. Read the corresponding domains of T. A bundle ends in its head after a right-nested tail. No row starts with a meet. Strip the meets, recover the rows and invert the role and label indices. Induction recovers every table exactly. On malformed inputs use defaults. Reprint and compare both types in full, then check finite coverage.")
    p.math("E ∈ C and safe   ⇔   for every trace c, E ∈ C and c fails on its table.", highlight=True, size=11.9)
    p.para("A trace is finite syntax. Check it recursively, scanning finite rows and keeping the same suffix for every child. Enumerate all traces by length and index bound together. The safe members of C form a Π⁰₁ set, meaning the complement is recognizable. Every recognizable language has a register program P. The computable map x ↦ E(P,x) always lands in C and reduces its complement to this set. Hence the set is Π⁰₁-complete. Unsafe members admit a typed term reaching δ δ.")
    p.heading("Arbitrary inputs")
    p.para("Take a packet containing a finite context, term, proposed type and proof tree. Check context width and each typing rule against E, including a finite congruence tree for each conversion. Induction gives soundness and a packet for every typing. Define R(E,p,k) to accept an invalid packet or the absence of a reduction path of length k from its term.")
    p.para("List root and child steps, including under λ. The list is finite by structural recursion. Absence fails at zero. At k+1 require absence at k on every successor. A bound implies strong normalization by induction. Conversely induction on strong normalization gives a bound one above the maximum for the finite successor list, taking zero for the empty maximum.")
    p.para("Thus safety is ∀p ∃k R(E,p,k), a Π⁰₂ upper bound. Pages 35 to 45 prove this sharp and give a numerical test.")
    p.para("Two failure tests are Σ⁰₁-complete. Seek a typed term reaching δ δ or, separately, a nonempty cycle. Enumerate valid packets with finite paths, checking the endpoint or a strict return. Either implies unsafety and both hold for every unsafe output on page 2. So the same register map proves hardness. Both miss the unsafe theory on pages 13 to 15.")
    finish(p, [("Syntax", [("Inverse", lean("Degree/Inverse","roundtrip")), ("Class", lean("Degree/Check","image")), ("Test", lean("Degree/Boundary","universal")), ("Hardness", lean("Degree/Boundary","hard")), ("Cycle", lean("Period/TraceCycle","covered_unsafe_cycle_iff"))]),
               ("Scope", [("Packets", core("Effective","finite_test_iff")), ("Paths", core("Depth","strong_iff")), ("Bournez, Thm 8.9", COMPUTATION), ("Register codes", lean("Counter/Compile","fixed"))])])

    p = Page(pdf, 5, "Proof A   /   construction", "Two readings of one trace", links)
    p.para("Table lemma. For any covered table s, its single equation is unsafe exactly when one trace succeeds. Pages 5 to 8 prove the lemma, including arbitrary open terms in the converse.", lead=True)
    p.heading("Write the two types")
    p.para("Reserve atom 0 for n. Use atoms 2i+1 for role i and 2i+2 for label i. For entries x₀,…,xₖ take x₁ ∩ (… ∩ (xₖ ∩ x₀)…), or x₀ alone. A demand bundle means the meet of r → A over its entries. Start T at the goal bundle. For each slot in list order, prepend an arrow with that slot’s type as domain. Thus the last slot is outermost. A marker has its role. For an operator take the meet of its row types. Stop contributes A, Grow contributes the child bundle → A and Move contributes r → B → A for its row (r,B,A).")
    p.para("For U use the same construction starting at Y → N. Use Y, H, K, W for marker, Stop, Grow, Move respectively. Use N, H and Y from page 1 and put")
    p.math("K = ((Y → H) → H) ∩ ((Y → N) → N)",
           "W = (Y → H → H) ∩ (((H → N) → H → N) ∩ (Y → N → N))")
    p.heading("A successful trace gives a loop")
    p.para("Abstract the slots in outermost-first order and then the initial marker. Index 0 denotes the nearest binder. For Stop use the indicated variable e. For Grow use g (λy.child). For Move use t y child, with y the named marker. Induct on a successful check. Project the row from the operator type. At Grow, abstract over each requested marker, then pair the typings of the same abstraction. At Move use the projected role and child. Pairing the initial demands types the single resulting term at T.")
    p.para("Convert to T ∩ U and project U. Supply I, δ, λf.f I and λm v.m v by slot kind, in argument order, then I. For K use I at Y in both cases. For W project H → H or N → N from Y in the outer cases and use H → N directly in the middle. Each marker becomes I. Stop returns δ, Grow passes I into its child and Move applies I to its child. Induction gives V : N reducing to δ. Page 1 now gives the required loop.")
    p.heading("Real terms for the converse")
    p.para("Call m inert if for every type it has that type in some equation-free context, chosen separately. Use the ordinary D theorem that typability is equivalent to strong normalization. Variables are inert. If m is inert and u strongly normalizes, type u at some A and m at A → B for arbitrary B. Intersect their contexts entry by entry. Projection recovers both typings, so m u is inert.")
    p.para("Interpret n by inertness, meets by intersection and real arrows by mapping every input member into the result set by application. By joint induction each real type contains all inert terms and implies strong normalization. For arrows apply the preceding fact in one direction and test on a variable in the other. Thus real N is precisely inertness.")
    finish(p, [("Trace", [("Compiler", lean("Trace/Tables","equations")), ("Typing", lean("Trace/Compile","program_typed")), ("Run", lean("Trace/Run","accepted_unsafe")), ("Reaches Ω", lean("Period/TraceCycle","accepted_reaches_omega"))]),
               ("Real", [("Ordinary D", lean("Complete","ordinary_iff")), ("Inert", lean("Marker/Real","Inert")), ("Bounds", lean("Marker/Real","bounds")), ("Real N", lean("Marker/Real","real_N"))])])

    p = Page(pdf, 6, "Proof A   /   open terms", "What substitution can reveal", links)
    p.heading("Head expansion")
    p.para("A head step contracts ((λx.b) u) v₁ … vₖ to b[u/x] v₁ … vₖ, allowing k = 0. If u strongly normalizes and the target is inert then the source is inert. Here is the ordinary D argument for any requested result type.")
    p.para("Type u by ordinary completeness and combine its context with the target’s by pointwise intersection. In the derivation of b[u/x], collect the types used for the substituted occurrences of x. Replace each occurrence by x and take the meet of all requests as its declaration. If unused, take the available type of u. At an application or intersection introduction merge requests by intersection and project to recover each premise. Under a binder rename to avoid capture and remove its unused declaration from each typing of u. Projections keep their premise requests. This induction reconstructs the body, with u typable at the chosen meet. Abstract and apply. Trailing arguments stay in place by replaying their application rules and any final intersection rules.")
    p.para("Hence membership in every real type expands over such a step. The atom case was just proved. Meets are immediate. At an arrow append the test input to the trailing arguments and use the result induction.")
    p.heading("Symbolic worlds")
    p.para("A world w labels every free index by plain(j) or slot(x), with x a full slot description, even one absent from s. A realization σ sends a plain index to variable j and a slot index to any member of its real type. Distinct indices with equal descriptions may receive different values. Substitution mσ is simultaneous and capture avoiding. Robust means mσ strongly normalizes for every σ realizing w.")
    p.para("A map ρ from w to v renames indices with v(ρ(i)) = w(i). It may identify them. Any realization τ of v pulls back to τ ∘ ρ. Adding a label to a world puts it at 0 and shifts old indices up one. Lift a map by fixing 0 and shifting its old values. Write m⁺ for the shifted term. Under a binder substitution fixes 0 and shifts all old images. Consequently renaming then realizing equals realizing by the pullback, and m⁺ realized in an extension gives mσ.")
    p.heading("Interpret the type constructors")
    p.para("Interpret n by inertness at every realization. Page 7 defines the other atoms. Meet requires both predicates. A symbolic A → B holds of f at w if for every map ρ into any v and every symbolic A input u there, (f renamed by ρ) u satisfies B there.")
    p.para("For types built from n alone this means real membership at every realization. Prove it by induction. In the forward arrow case fix σ and a real input a. Put w(i) at 2i and plain(i) at 2i+1. Copy a onto the odd indices. Every realization restores it, so domain induction gives a symbolic input. Use the even map and extend σ to this world. Result induction gives (fσ) a in the real output. Conversely pull each realization back along ρ and use both inductions. This proves the assertion for U.")
    finish(p, [("Expansion", [("Inverse", lean("Contexts","Has.inverse")), ("Root", lean("Contexts","expand_head")), ("Trailing inputs", lean("Complete","Expands.liftApp")), ("Real types", lean("Marker/Real","Real.expand"))]),
               ("Worlds", [("Fits", lean("Marker/World","Fits")), ("Extension", lean("Marker/World","realize_push")), ("Arrow", lean("Marker/World","point_arrow")), ("Transfer", lean("Marker/Transfer","transfer"))])])

    p = Page(pdf, 7, "Proof A   /   interpretation", "Which symbolic terms count?", links)
    p.para("Fix s. The role and label atoms mean existence of finite trees Role(r,w,m) and Cell(A,w,m). The following clauses are exhaustive. A plain spine is a variable with a plain label applied to zero or more robust terms. Write w[r] for w extended by a marker of role r.")
    p.heading("Tree rules")
    p.para("Every plain spine has every Role and Cell. Both predicates allow undoing a symbolic head step whose contracted argument is robust. A bare variable with marker label r has Role r. For each operator below the head index i must be labelled by that exact slot and the slot must occur in s. Write xᵢ for its variable.")
    p.para("Stop listing A gives Cell A to xᵢ. A Grow row (ds,A) gives Cell A to xᵢ f when for every (r,B) in ds we have Cell(B,w[r],f⁺ x₀). A Move row (r,B,A) gives Cell A to xᵢ u v when Role(r,w,u) and Cell(B,w,v) hold.")
    p.heading("Four properties of all interpretations")
    p.para("Realized roles belong to Y and realized cells to H. Induct on the trees. A plain spine realizes to an inert term by page 5. Bare markers and Stop use their real types. For Grow take one demand, possible by nonemptiness, and extend σ by any real Y input u. The child realizes to (fσ) u in H. Thus fσ has real Y → H and the first K arrow applies. Move uses the first W arrow. A head step remains a head step after substitution. Robustness supplies the argument condition on page 6 for real expansion.")
    p.para("Consequently all atoms imply robustness, admit plain spines, respect maps and allow that head expansion. The last two facts follow by tree induction, lifting the map at Grow, and by the expansion rule. For n use pullback and real expansion. Meets preserve all four properties. At arrows test on a new plain variable to get robustness of the function as a subterm. A renamed plain spine extends by the offered robust input. For maps compose them. For expansion rename the step and append that input to its trailing arguments.")
    p.heading("Why even nested conversions are sound")
    p.para("Suppose T implies U at every world. Then T and T ∩ U have equal interpretations. By induction this holds for every equal pair in the generated congruence. At either constructor replace the equal predicate in its defining formula, including under the universal arrow test. No arrow decomposition is needed.")
    p.para("Induct on typing after substituting arbitrary symbolic terms satisfying their declarations. Lookup uses the substitution. Application uses the identity map and intersection rules use conjunction. At abstraction rename the substitution along the offered map, extend it by the offered input and apply body induction. This gives the contractum. Expand using robustness of the input. Conversion uses the equality just proved. In the world plain(i) at i, variables satisfy every declaration and the identity realizes this world. Robustness now proves safety for open terms.")
    finish(p, [("Trees", [("Role", lean("Probe/Trees","Role")), ("Cell", lean("Probe/Trees","Cell")), ("Real Y", lean("Probe/Trees","role_real")), ("Real H", lean("Probe/Trees","cell_real")), ("Atoms", lean("Probe/Slots","good_atoms"))]),
               ("Safety", [("Arrows", lean("Marker/Sound","Good.arrow")), ("Equality", lean("Marker/Sound","Valid.congr")), ("Substitution", lean("Marker/Sound","Valid.fundamental")), ("Safety", lean("Marker/Sound","Valid.safe"))])])

    p = Page(pdf, 8, "Proof A   /   extraction", "Recover one shared trace", links)
    p.para("Call m active at σ if mσ is not inert. Suppose a symbolic T term fails U. By page 6 some realization, real slot inputs and a final Y input yield an active result, since real N is inertness.")
    p.heading("Turn the failure into simultaneous trees")
    p.para("An index labelled by an original slot satisfies its symbolic type. Marker and Stop use the bare rules. For Grow test each arrow on a function satisfying its bundle. In each demanded extension that function accepts the fresh marker by the role rule, giving the required child. For Move carry the role argument along any further map, then use the child cell. These checks hold after every map, so give the required arrows.")
    p.para("Apply the T term to fresh slot variables in argument order, shifting at each extension. Realize each by the corresponding real input. For every goal demand apply to the same new index 0 with that demand’s role. Realize it by the same final Y input. The push law on page 6 gives Cell trees on identical active syntax with a common σ. Only marker roles vary.")
    p.heading("The strengthened induction")
    p.para("Given Cell(A,w,m), σ realizing w, m active at σ and any index map d, produce a trace c working for every Cell(B,v,m) with σ realizing v, in every slot list g representing v via d. Representation requires g[d(i)] = x whenever v(i) is slot(x) and x occurs in s. Here d selects list positions. Induct on the first tree only.")
    p.para("A plain spine is inert, hence impossible. If the first tree undoes a head contraction, every other tree must do so too. A variable spine admits no head contraction. A head redex has a unique target by inspection of the left spine. The target stays active since otherwise page 6 gives inertness before the step. Recurse on that smaller tree. This argument on a Role tree instead ends at a single bare index j whose role matches in each world.")
    p.para("Otherwise the same head i and its number of arguments force Stop, Grow or Move in every tree. Use d(i). Stop finishes. For Grow the second K arrow forces some real Y input making the child active. Otherwise fσ would map Y into N. Extend σ by that one input for every role. Recurse on the first child with d lifted. Prepending each demanded marker to g preserves representation, so this one suffix passes every child test.")
    p.para("At Move the realized marker has Y and the child has H by page 7. An inert marker would have H → N, so the middle W arrow would give N. An inert child would give N by the last arrow. Thus both are active. Take the common Role index j. Coverage puts its role among the fixed marker slots of s. Hence representation applies at j, even for a newly pushed marker. Use d(j) and recurse on the child.")
    p.para("Initially choose one fixed occurrence for every old description present in s. Lift this choice at the goal marker, preserving every new position thereafter. The induction gives one successful trace. Without a trace T therefore implies U everywhere. Page 7 proves safety.")
    finish(p, [("Inputs", [("Slots", lean("Probe/Slots","slot_typed")), ("Representation", lean("Extract/Program","Represents")), ("Initial tests", lean("Extract/Equivalence","demand_test"))]),
               ("Proof", [("Head", lean("Marker/Real","Head.unique")), ("Marker", lean("Extract/Invert","shared_role")), ("Extract", lean("Extract/Program","extract")), ("Full lemma", lean("Extract/Equivalence","safe_iff_no_program"))])])

    p = Page(pdf, 9, "Proof B   /   sharp witness", "One call captures every failure", links)
    p.para("Fix o and I = λx.x. Safety is equivalent to strong normalization of every F I typable at o → o with closed normal F and a three-step path to I. Write K = λu.I.")
    p.para("Take any E-typing of M. Bind all free variables to obtain a closed "
           "term N. The typing extends by arrow introduction. Any infinite reduction "
           "of M persists under the new lambdas. Put U = K N. Since K ignores N, "
           "we can type U at A = o → o whatever the type of N.")

    p.heading("One fresh variable delays every application")
    p.para("Choose z fresh. Rename binders to avoid capture.")
    p.math("G(x) = x                 G(λx.P) = λx.G(P)",
           "G(P Q) = z G(P) G(Q)", highlight=True)
    p.para("All applications now have head z. Hence F = λz.G(U) is closed and "
           "normal. With B = G(N) and B′ = B[I/z] we have (λz.z K B) I → I K B′ → K B′ → I. "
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
    p.para("Conversely safety applies directly to each such call.")

    p.heading("Why two steps can never suffice for a divergent call")
    p.para("For normal F, either F I is normal or its only first step substitutes "
           "I into a normal body. Every redex then present has form I V. Contracting "
           "one preserves every other one. Disjoint calls are untouched, calls in V "
           "survive, and an enclosing call still has head I. If the second step "
           "finishes, there was no competing choice. All paths therefore finish. "
           "This needs no typing or closedness. M = δ δ under o = o → o attains three.")
    p.heading("Divergence without a cycle in any reduct")
    p.para("Put D(a,b,c) = a ∩ ((a → b) ∩ (b → c)). Let P = D(a,b,c), Q = D(d,e,f) and E = {P = Q → f}. Then J = λx.x(x x) has both P → c and Q → f by projection, hence P by conversion. Thus J J has c. J J → J (J J) repeats inside. All reducts are trees of applications of J. Every step replaces J S by S (S S) and strictly increases size since S contains at least one J. No cycle is reachable. For this E another witness remains possible. Page 13 changes E.")
    p.finish([("Lean", [("Close M", core("Guard","close_term")), ("Normality", core("Guard","guard_normal")),
                         ("Typing", core("Guard","guarded")), ("Recover U", core("Guard","single_reduces"))]),
              ("Checks", [("Build F", core("Guard","make_probe")), ("Exact length", core("","sharp_probe")),
                         ("Two steps", core("Optimal","two_steps_force_strong")), ("Growth", lean("Period/Growing","growM_no_reachable_cycle"))])])

    p = Page(pdf, 10, "Proof B   /   characterization", "What the type tables must agree on", links)
    p.para("X(g) is a set of types in context g. Write cl for closure under pairing, "
           "projection and conversion, and a :: g for adding a first declaration.")
    p.math("Pᵢ(g) = cl { g(i) }",
           "L(X)(g) = cl { a → b  |  b ∈ X(a :: g) }",
           "(X · Y)(g) = cl { b  |  some a has a → b ∈ X(g) and a ∈ Y(g) }")
    p.para("At arity k a head is Pᵢ (0 ≤ i < k) or a product head · full at k. A full "
           "table is a head or L of a full table at arity k + 1.")
    p.heading("An exact condition on E")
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
           "Page 9 constructs such an F satisfying the premise for every original typing.")
    p.para("For example, pairing an arbitrary left tree with an unrelated right one would fail even for E empty. On the left take λz.I. On the right take λz.z δ δ. It is normal, yet applying it to I reaches δ δ, so it cannot have the required ordinary match.")
    p.heading("The cost of a single match")
    p.para("Fix E = {o = o → o}. Induction types every M at o, so page 9 gives "
           "the premise. A match implies M strongly normalizes. If it does, type M "
           "in ordinary D and repeat page 9 to get the same F and hence a match. "
           "This encodes strong normalization in one tree for a fixed unsafe E. The decision proof on pages 1 to 3 varies E.")
    p.finish([("Lean", [("Operations", lean("Tables","table_app")), ("Same F", lean("Basis","Basis.realize")),
                         ("Match", lean("Basis","accepts_iff")), ("Criterion", lean("Identity","tlca11")),
                         ("Example", lean("Witness","worked_table"))]),
              ("Details", [("Ordinary D", lean("Complete","ordinary_iff")), ("Barenbaum et al., Cor. 4.1", ORDINARY),
                           ("One match", lean("Scope","individual_test")), ("Exact transfer", lean("Scope","probe_strong_iff"))])])

    p = Page(pdf, 11, "Proof C   /   examples", "Why the extra arrow is harmless", links)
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
    p.para("In detail, take the meet in the mixed order of all pairs x with F(x) ≤ x. For each such x, the meet m satisfies F(m) ≤ F(x) ≤ x. Hence F(m) ≤ m. Applying F again gives F(F(m)) ≤ F(m), so F(m) itself occurs among the pairs. Thus m ≤ F(m). This proves the required fixed point property without iterating over terms.")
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

    p = Page(pdf, 12, "Proof D   /   alternate reduction", "A row for each letter", links)
    p.para("SSTS01 asks whether some nonempty word of zeros can become all ones. "
           "A finite list gives rules ab → cd on natural numbers. Apply a rule to "
           "any adjacent pair. For example, 00 → 12 and 20 → 11 give 000 → 120 → 111.")
    p.para("Here is the earlier proof via SSTS01. It uses the external undecidability theorem linked below. The register proof on pages 1 to 8 is independent of it. We adapt the parallel tests of Dudenhefner and Rehof to the trace language of page 2. Include fixed markers of all three roles. A single trace must serve the whole word, so a rewrite must work at the same index in every test.")
    p.heading("Choose a length")
    p.para("Start with demands (D,P) and (D,Z), one position and a guard. "
           "Use roles L,R,D. Give the two Grow slots exactly these rows.")
    for row, cells in enumerate([("Parent", "First P", "Other M", "Guard Z"),
                                 ("Expand", "(R,M)", "(D,M)", "(L,P) and (D,Z)"),
                                 ("Start", "(D,0)", "(D,0)", "(D,G)")]):
        for j, cell in enumerate(cells):
            p.put(L + [0, 147, 275, 413][j], p.y, cell,
                  "Bold" if j == 0 or row == 0 else "Sans", 11.4,
                  SEA if row == 0 else INK, "left" if j == 0 else "center")
        p.y += 19
    p.y += 6
    p.para("After k expansions there are k+1 positions P,M,…,M and a guard Z. "
           "Each expansion copies the guard to make a new first position. All its "
           "old edge markers are D. The new marker has L,R on "
           "the new first pair and D elsewhere. Thus each adjacent pair has its own "
           "marker. Start adds a uniform D and gives zeros and G. No Move or Stop "
           "admits Z, so any success must reach Start.")
    p.heading("Read the rewrite steps")
    p.para("Give each rule ab → cd one Move slot. Use distinct labels for symbols, "
           "separate from P,M,Z,G. Let x range over 0, 1 and all right-hand letters.")
    p.math("(L,c,a)             (R,d,b)             (D,x,x)             (D,G,G)")
    p.para("G forbids Grow and forces D at the chosen index. This excludes fixed L "
           "and R. Drop all-D steps. At length one there is no edge. Every other legal choice forces one "
           "rewrite at the chosen edge. The only Stop accepts G and 1. Thus success "
           "gives a run. Conversely expand to the required length, use Start, then "
           "the matching slot and edge for each step, then Stop. Unchanged letters "
           "always belong to the stated alphabet by induction.")
    p.para("This singleton is unsafe exactly when the word problem has a positive answer. A safety test would decide it by negation. The choice of word length belongs to the trace. The finite compilation uses the rule list alone.")
    p.heading("Verification")
    p.para("Run ./standalone/check-reduction.sh with Lean 4.33.1. The source links point to proof revision db4b1f16cdc3. The repository includes the independent sharp-witness checker and a complete audit. These are AI-assisted results. We make no priority claim.")
    finish(p, [("Sources", [("Dudenhefner and Rehof", DR), ("SSTS01", SSTS+"SSTS.v#L23-L38"),
                            ("Undecidability", SSTS+"SSTS_undec.v#L19-L25")]),
               ("Lean", [("Row rules", lean("Trace/Tables","Checks")), ("Tables", lean("SSTS/Source","ops")),
                         ("Coverage", lean("SSTS/Source","covered")), ("Both directions", lean("SSTS/Reduction","accepts_iff"))])])


    p = Page(pdf, 13, "Proof E   /   separation", "An unsafe theory with no cycles", links)
    p.para("One equation allows an infinite reduction, yet no term it types can reach a nonempty β-cycle. We prove this first for an auxiliary list of three equations, then transfer the exclusion to the single equation.", lead=True)
    p.heading("Growth under a variable")
    p.para("Use distinct atoms X, q, r. Write A ≤ B for the fixed equation A = A ∩ B. Conversion and right projection take a typing at A to one at B. The list is")
    p.math("(X → r) ≤ X                 X ≤ (X → q)                 r ≤ q", highlight=True)
    p.para("Declare h at q → r and put D = λx.h(x x). Under x of type X we have x x of type q. So D has X → r, hence X. Thus D D has q and reduces to h(D D). Repeating inside gives an infinite path. As a check, if we add q ≤ r then δ = λx.x x also has X → r, so δ δ gives a one-step cycle.")
    p.math("D D    →    h (D D)    →    h (h (D D))    →    ⋯", highlight=True)
    p.heading("All typable terms reach weak head form")
    p.para("Return to the three equations. Let W(m) mean that following only the function spine reaches a lambda or a variable with any arguments. Stop there. For example h(D D) is already in weak head form. W(f u) implies W(f) by following the spine until f exposes a lambda or a variable. A head step to a term in W suffices for membership.")
    p.para("Write Pᵢ(B) for the terms passing the test for type B at level i. At level 0 put P₀(r) = W and let every other atom admit all raw terms. At level 1 all atoms except X denote W. At X require W(m) and W(m u) for every raw u, even divergent ones. Interpret meets by intersection.")
    p.math("f ∈ Pᵢ(A → B)   ⇔   ∀ j ≤ i, ∀ u ∈ Pⱼ(A), f u ∈ Pⱼ(B).", highlight=True, size=11.7)
    p.para("P₁(B) is contained in P₀(B) by induction. At an arrow simply retain j = 0.")
    p.para("Check each inclusion. At level 0 all three targets impose no restriction. At level 1 a function passing X → r has passed the level 0 arrow test, so applying it to any raw input gives W. Hence it passes X. Conversely, for an input function at X the same property gives X → q. Finally r gives q. Thus the equations identify equal predicates at both levels. This equality is a congruence since meets and arrows use only these predicates.")
    p.para("All tests admit variable spines and are closed backwards under a head step. At arrows append the test input to the spine or step. Induction on typing now validates every substitution passing the context tests. For a lambda retain the earlier context tests, extend by the offered argument, apply induction and undo the head contraction. Use the identity substitution at level 1. Every result then has W by induction on types, testing an arrow on a variable.")
    finish(p, [("Example", [("Equations", lean("Guarded/Theory","rules")), ("Typing", lean("Guarded/Theory","start_type")), ("Divergence", lean("Guarded/Theory","start_diverges")), ("Reverse control", lean("Guarded/Theory","reverse_control"))]),
               ("Tests", [("Levels", lean("Guarded/Layers","test")), ("Conversion", lean("Guarded/Layers","respects")), ("Substitution", lean("Guarded/Layers","fundamental")), ("Weak head", lean("Guarded/Layers","weak_head"))])])

    p = Page(pdf, 14, "Proof E   /   preservation", "Typing and the head bound", links)
    p.heading("Typing survives the path to a putative cycle")
    p.para("Use only the three auxiliary equations. For a lambda with body m, impose a condition on its result type. At A → B require m to have B under the extra declaration A. At X require r under X. At every other atom require nothing. At a meet require both conditions.")
    p.para("Each equation preserves this condition in both directions. The first adds a copy of the same requirement. The second adds q under X, which follows from r under X. The third is vacuous. In a surrounding arrow one can change the bound declaration by conversion at each use of the variable, and change the body result by conversion. Surrounding meets preserve equivalence by conjunction.")
    p.para("Induct on the lambda typing. Abstraction supplies the body premise. Pairing and projection act on the conjunction. Conversion preserves the condition as just proved. No other rule concludes a lambda typing. We need inversion only when the final result is an arrow. The unrestricted atom cases need no claim about their inhabitants.")
    p.para("At a root contraction, inversion gives a body typed under the domain declaration. Substitute the typed argument by induction on the body derivation, lifting under binders. Induction on typing handles steps in either child and under a lambda. For a meet or conversion repeat that rule after induction on the premises. Thus the same context and type hold along the whole finite path to a putative cycle.")
    p.heading("The number of remaining head steps cannot increase")
    p.para("Let B(k,m) mean that m reaches weak head form within k head steps. We show B(k,m) persists along every finite reduction. At zero, a lambda or variable spine keeps its shape. Suppose the head step m → v leaves a bound k. A different step m → n leaves a head step n → z with v →* z.")
    p.para("To see this, write m as (λx.b) u with trailing arguments. A step b → b′ survives in b[x := u] by induction on the step, using composition of capture-free substitutions in its root case. A step u → u′ gives b[x := u] →* b[x := u′]. Induct on b. At x take the step, at other variables take no step, at an application concatenate both paths, and under a binder shift the step past the new index. This handles erasure and duplication. A step in a trailing argument survives once. Appending all remaining arguments lifts each path. These exhaust the cases.")
    p.para("By induction at k, z still has bound k. Hence n has bound k+1. Taking the head step itself also respects k+1. Induction on path length now proves persistence. A root contraction strictly decreases the least bound, so cannot occur anywhere on a cycle. Rotate the cycle to that contraction to see the contradiction.")
    finish(p, [("Typing", [("Body", lean("Guarded/Preservation","Body")), ("Inversion", lean("Guarded/Preservation","inversion")), ("Substitution", lean("Guarded/Preservation","replace")), ("Preservation", lean("Guarded/Preservation","preserve_all"))]),
               ("Bound", [("Head cost", lean("Guarded/Head","Budget")), ("Residual", lean("Guarded/Head","residual")), ("All paths", lean("Guarded/Head","Budget.path")), ("No return", lean("Guarded/Head","no_root_return"))])])

    p = Page(pdf, 15, "Proof E   /   singleton", "Why another term cannot cycle", links)
    p.heading("Project a cycle into a smaller term")
    p.para("Assume a term typable under the three equations reaches a cycle. By preservation the cycle starts at a typable term. Choose a smallest typable term on any nonempty cycle, counting syntax nodes. Page 13 supplies a finite bound on its weak head steps. By page 14 no step in the cycle can contract the whole term.")
    p.para("A variable cannot move. For a lambda the entire cycle is inside the body. For an application each step lies in exactly one child. Keep just the steps on the left to obtain a return path there, and likewise on the right. At least one of the two paths is nonempty.")
    p.para("In the typing of the starting term, pass through any final conversions and intersection rules to an abstraction or application rule. Its premise gives a fixed typing for the selected child, with an extra declaration in the body case. Preservation keeps that typing along the projected path. The child is smaller, contradicting minimality.")
    p.heading("Transfer to one equation")
    p.para("With the same atoms X, q and r, use just the following equation.")
    p.math("A = X ∩ (X → q)           T = A → r           E = { T = T ∩ A }", highlight=True, size=11.7)
    p.para("Declare h at q → r as on page 13. For D = λx.h(x x), give x the type A. Projection gives both X → q and X, so x x has q and D has T. Convert D to T ∩ A and project A. Apply the same projections to the two copies of D to give D D the type q. Its infinite path is unchanged.")
    p.para("The second auxiliary equation says X = A. By congruence T equals X → r. The first auxiliary equation therefore entails T = T ∩ A. Induction on congruence and then on typing transfers every E-typing to the three-equation system without changing its subject. Any reachable cycle for E would contradict the result above. We did not assume preservation for E.")
    p.heading("What this settles")
    p.para("Thus no search for an exact return, even after any finite path from any typable term, detects every failure. The singleton is outside the covered class of page 4. Pages 16 and 17 give a stronger test that detects the surviving copy of D D. Page 27 rules out every complete and sound procedure.")
    finish(p, [("Cycle", [("Projection", lean("Guarded/Separation","no_loop")), ("Arbitrary stem", lean("Guarded/Separation","no_cycle")), ("Three equations", lean("Guarded/Separation","separation"))]),
               ("Singleton", [("Typing", lean("Guarded/Singleton","single_start")), ("Equation", lean("Guarded/Singleton","single_equation")), ("Transfer", lean("Guarded/Singleton","transfer_typing")), ("Theorem", lean("Guarded/Singleton","singleton_separation"))])])

    p = Page(pdf, 16, "Proof F   /   recognition", "A finite test for growing terms", links)
    p.para("In D D → h(D D) the original term survives as a subterm. Allowing a substitution too gives a sound test strictly stronger than cycles.", lead=True)
    p.math("Γ ⊢ M : A          M →* t          t → u →* v          tσ occurs in v", highlight=True)
    p.para("Only M needs a typing under E. The paths use full β-reduction. The first arrow out of t is compulsory. Compare raw de Bruijn indices on any subtree, including v itself. An index free in that subtree can refer to a binder outside it. This adapts the loop test of Zantema and Geser.")
    p.para("A substitution ρ maps free indices to terms. Under λ use ρ⁺, fixing 0 and sending i+1 to ρ(i) shifted up by one. Structural induction gives (tσ)ρ = t[i ↦ σ(i)ρ]. At a binder the two lifts compose because substitution by ρ⁺ on a shifted image gives the shifted result, by induction on that image.")
    p.para("Hence a step remains a step after substitution. For (λb)a the two orders agree since b[a]ρ = (bρ⁺)[aρ], where brackets plug index 0 and lower the rest. On index 0 both give aρ, on i+1 both give ρ(i). The other cases lift the step through either application child or through λ with the lifted substitution.")
    p.heading("Why an accepted term diverges")
    p.para("Every tρ has a path of length k, by induction on k uniformly in ρ. At zero take the empty path. If tρ had no path of length k+1, then uρ would admit none of length k. Neither could vρ, since we could prepend the path from uρ and truncate.")
    p.para("The bound passes to subterms by lifting each step through the surrounding syntax. At the chosen occurrence we find (tσ)ρ′. Here ρ′ lifts ρ once per enclosing binder. Composition makes this another instance of t. Apply the induction hypothesis with the new substitution.")
    p.para("Take ρ to be the identity. Every strongly normalizing term has a bound by taking one above the maximum for its finitely many successors (page 4). Thus t and its predecessor M fail strong normalization. We used no preservation of typing along the path.")
    p.heading("Exactly which certificates can be found?")
    p.para("Check a finite typing derivation, each step by enumerating redex positions, and the occurrence by listing subtrees. Only indices below the free width of t need images. Fill the rest by identity. Conversely any witness supplies those finite lists and a typing packet. Enumerate by total size and largest index together. Each stage is finite.")
    p.para("This language is Σ⁰₁-complete. It includes all cycles, so page 4 gives hardness on the covered family. The singleton on page 15 proves strict inclusion. Page 27 proves that this test also misses some unsafe E.")
    finish(p, [("Test", [("Witness", lean("Loops/Sound","Witness")), ("Depth", lean("Loops/Sound","Repeats.unbounded")), ("Soundness", lean("Loops/Sound","sound")), ("Checker", lean("Loops/Check","check")), ("Equivalence", lean("Loops/Check","certificate_iff"))]),
               ("Scope", [("Strictness", lean("Loops/Sound","strict")), ("Covered", lean("Loops/Sound","covered")), ("Tests", lean("Loops/Controls","controls")), ("Zantema and Geser, §1", "https://ics-archive.science.uu.nl/research/techreps/repo/CS-1996/1996-03.pdf#page=1")])])

    p = Page(pdf, 17, "Proof F   /   limits", "One path can hide a witness", links)
    p.para("A closed term can run forever without passing the test on page 16, even if we inspect every reachable subterm. In this example, changing the subject recovers a witness under the very same equations.", lead=True)
    p.heading("The growing argument")
    p.math("F = λd x.x (λy.d) x          N₀ = λx.x          Nₙ₊₁ = λy.Nₙ", highlight=True)
    p.para("Start at F N₀ F, associating applications to the left. All possible reductions alternate between the two forms shown below.")
    p.math("F Nₙ F    →    (λx.x Nₙ₊₁ x) F    →    F Nₙ₊₁ F")
    p.para("F and every Nₙ are closed normal forms. In the first state only F Nₙ can contract. In the second state the function body is normal, so only the whole application can contract. Both assertions include steps under lambdas. Thus the path is unique and infinite.")
    p.para("Each proper subterm takes at most one step. By page 16 any term with a return must diverge. So the focus of a return would be a whole state. Every state is closed, hence its instance could only be that same state, and could only occur at the root of a later one.")
    p.para("But the phases have different left children, an application and an abstraction. Within each phase we can read n from the number of leading lambdas in the seed, n+1 or n+2 respectively. The ranks 2n and 2n+1 strictly increase. No state ever recurs.")
    p.heading("Change the subject, keep the theory")
    p.para("For a concrete typing take E = {o = o → o}. Assign o to every variable, convert each function to o → o at application and each abstraction back to o. This types F N₀ F at o.")
    p.para("Now suppose any E types F u F. Replacing a particular occurrence of u by a variable z gives a typing of F z F under E in a new context. Here is the special case of inverse substitution we need.")
    p.para("Follow the left application child and then the right one to u in the typing proof. Pass through conversions and projections. At intersection introduction follow both branches. Each application has a premise for each child. Thus a nonempty finite list of types is requested at that position. No binder lies on the way.")
    p.para("Give z the meet of this list. Replace each proof for that occurrence by lookup and projections. Take a fresh name and weaken the other premises. Both copies of F are closed, so we can use index 0 in the new context. Rebuild the same typing rules. Now")
    p.math("F z F    →    (λx.x (λy.z) x) F    →    F (λy.z) F", highlight=True)
    p.para("The last term is an instance of the first. This repairs the test for this family. For arbitrary E the hard step is to justify a suitable abstraction when later steps also inspect the changing data.")
    finish(p, [("Path", [("First step", lean("Drift/Example","first_next")), ("Second step", lean("Drift/Example","second_next")), ("Rank", lean("Drift/Example","Orbit.index")), ("No return", lean("Drift/Example","escaping"))]),
               ("Typing", [("Inversion", lean("Contexts","Has.inverse")), ("Return", lean("Drift/Example","parameter")), ("Any seed", lean("Drift/Example","generalize_call")), ("Example", lean("Drift/Example","inhabited"))])])

    p = Page(pdf, 18, "Proof G   /   testing an encoding", "A loop in a discarded argument", links)
    p.para("To encode divergence one must also prove safety when the intended computation terminates. Here one identity type lets a different input start a loop. A second demand makes this example safe.", lead=True)
    p.math("F = λi h.h (i δ) (i I δ)           δ = λx.x x           I = λx.x", highlight=True)
    p.heading("Two singleton theories for the same call")
    p.para("Take eleven distinct atoms x₁, y₁, x₂, y₂, V, A, B, C, a, b, r. Write D(x,y) = (x ∩ (x → y)) → y. Put P = D(x₁,y₁) and Q = D(x₂,y₂). The notation X ≤ Y stands for the fixed equation X = X ∩ Y. We use only conversion and projection.")
    p.math("L = (P → A) ∩ ((V → V) → Q → B)       R = (A → B → C) → C",
           "T = L → R             U₁ = a → a             U₂ = U₁ ∩ (b → b)",
           "E₁ = { T ≤ U₁ → r }                    E₂ = { T ≤ U₂ → r }", size=11.9)
    p.para("With i of type L, use P for the first δ and Q for the second. Project both arrows of L and give I the type V → V. This gives i δ type A and i I δ type B. Abstract h and i to give F type T without equations. Under either theory convert and project to obtain the corresponding arrow to r. Since I has both required identity types, F I has r under either theory.")
    p.heading("One demand admits a different input")
    p.math("J = λx.(λw.x)(F (λy.x))")
    p.para("At x of type a, the constant function λy.x has U₁. Under E₁ the inner call has r. Take w of type r, so J has U₁ and F J has r. Its first step exposes J δ inside the body under h. There, writing K = λy.δ, we may take the following steps.")
    p.math("J δ → (λw.δ)(F K) → (λw.δ)(λh.h (K δ) (K I δ))",
           "→ (λw.δ)(λh.h (K δ) (δ δ))", highlight=True, size=11.8)
    p.para("The inner δ δ contracts to itself. Discarding the argument would hide this cycle. Full reduction may stay inside it forever.")
    p.heading("Two demands protect every typing in this example")
    p.para("Use the candidates of page 11. Assign the strong normalization candidate s to x₁, y₁, x₂, y₂ and C. Both P and Q denote p = D(s,s). Give V, A, B and a the value p, give b the candidate arrow p → p, and give r the value of R.")
    p.para("Now L and U₂ both denote (p → p) ∩ ((p → p) → (p → p)). Thus T and U₂ → r agree. Intersecting a candidate with itself changes nothing, so the model validates E₂. Every variable belongs to every candidate. Apply the substitution lemma with the identity substitution to obtain strong normalization for all E₂ typings, including F I.")
    finish(p, [("Typing", [("Types", lean("Copy/Identity","demands")), ("F", lean("Copy/Identity","source")), ("J", lean("Copy/Identity","fake_type")), ("Cycle", lean("Copy/Identity","cycle"))]),
               ("Safety", [("Interpretation", lean("Copy/Identity","val")), ("Matching", lean("Copy/Identity","matched")), ("Safety", lean("Copy/Identity","safe")), ("Both claims", lean("Copy/Identity","separation"))])])

    p = Page(pdf, 19, "Proof G   /   identity demands", "Two tests cover every identity type", links)
    p.para("Any finite list of these equations is safe. Each entry has its own distinct atoms a, b and arbitrary A. Atoms may recur across entries and in A.", lead=True)
    p.math("U = (a → a) ∩ (b → b)                U = U ∩ (A → A)", highlight=True)
    p.para("Taking A = U gives i i type U under i at U. Hence (λi.i i) I is typable.")
    p.heading("A model with two tests")
    p.para("Use the world maps and arrow test of pages 6 and 7, changing the realizations. A plain index can denote any inert term. A marked index has one label and can denote any strongly normalizing term, independently of the others. Call a term clean if all realizations strongly normalize and quiet if all are inert.")
    p.para("Allow a head step m → n of page 6 backwards if, for each realization, some context Γ gives ordinary typing expansion. In every context supporting Γ, each type of the realized n must also type the realized m. Page 6 proves this for a clean argument, even if erased, and permits trailing arguments. Interpret atom a by closing quiet terms and bare indices marked a under these backwards steps.")
    p.para("This gives cleanliness by ordinary completeness and expansion, intersecting contexts as needed. Maps pull realizations back. As on page 7, meets and arrows preserve cleanliness, quiet inclusion, renaming and expansion. At arrows test on a fresh plain variable for cleanliness. Inert terms stay inert on strongly normalizing inputs.")
    p.heading("Why the same function passes any demand")
    p.para("Take f in U, after any world map. Apply it to a fresh index 0, shifting old indices up. The identical application passes test a with 0 marked a and test b with 0 marked b. Insert any u in the interpretation of A at 0. We prove membership in A by induction on the first test.")
    p.para("If either test ends in quiet syntax, insertion preserves quietness since u is clean. If both end in a bare mark, it must be 0. Older indices have unchanged labels and a differs from b. This gives u itself. A bare variable admits no head step.")
    p.para("Otherwise both undo a head step. It is the same step, since the left spine has only one first redex. Insertion preserves it by substitution. Expansion persists since each realization extends by the image of u at 0. Induct on the common successor and expand in A. Thus f u belongs to A. The equations hold. Typing induction as on page 7 and a plain world give strong normalization.")
    p.heading("Distinctness matters")
    p.para("Use P from page 18. For the same a, b request P and P → P. If a = b, the variable i of type U gains both arrows needed in F, with both copies of δ using P. Thus F takes U. Under x of type a, λy.x has U, so J has U. F J reaches the same inner cycle. For this pair safety is exactly a ≠ b. Page 27 settles the general recognition question.")
    finish(p, [("Tests", [("Realizations", lean("Uniform/Tests","Allows")), ("Atoms", lean("Uniform/Tests","Test")), ("Joint test", lean("Uniform/Tests","joint")), ("Arrows", lean("Uniform/Tests","two")), ("Typing", lean("Uniform/Tests","fundamental"))]),
               ("Scope", [("Theorem", lean("Uniform/Tests","safe")), ("Self-application", lean("Uniform/Controls","self_control")), ("Repeated atom", lean("Uniform/Controls","alias_cycle")), ("Exact pair", lean("Uniform/Controls","exact_pair"))])])

    p = Page(pdf, 20, "Proof H   /   application", "Why the same tests fail for S", links)
    p.para("The equations for S S are safe, but the tests on page 19 cannot validate them. Passing a test means semantic membership. It gives no typing derivation.", lead=True)
    p.math("S = λf g x.f x (g x)           δ = λx.x x           I = λx.x",
           "T(A,B,C,D) = (A → B → C) → (D → B) → (A ∩ D) → C",
           "G(u) = λf g x.(λw.f x (g x)) (f u u)", highlight=True)
    p.heading("What passes the tests")
    p.para("Stable predicates imply cleanliness, admit quiet terms and respect world maps and backwards steps as on page 19. Assume stable atoms. First suppose A and B each admit a fresh marked variable in every world.")
    p.para("Apply f in A → B → C to a fresh A mark and then a fresh B mark, shifting old indices each time. The result in C is clean. Each realization extends by assigning both marks any closed strongly normalizing u. So f u u is clean.")
    p.para("After any world maps, take f, g, x as in T. Then f x (g x) belongs to C. Expand at the discarded f u u, then at all three abstractions using clean inputs. Thus G(u) passes T. Without the discarded call S passes T even without fresh marks.")
    p.para("Thus G(δ) passes T for all atomic tests on page 19. It fails a different test. Set A = D = B → C, keeping B,C atomic. We make no fresh mark assumption on this A. Now S still passes T and I passes its first domain (B → C) → B → C. But G(δ) I leaves I δ δ under two binders. Reduce there to δ δ and repeat. This violates cleanliness of the remaining arrow type.")
    p.heading("Three safe equations exclude the model")
    p.para("Use fresh L, R, O and four copies of T on sixteen other distinct atoms. Let U and V be the meets of the first and last pairs. Write X ≤ Y for X = X ∩ Y.")
    p.math("U ≤ L                      V ≤ R                      L ≤ R → O")
    p.para("Only A and B in each left copy need fresh marks. With k = λx.δ the equations force G(k) S at O. Under two binders its discarded S k k reduces to λx.δ δ. This contradicts cleanliness at the plain world with identity realization.")
    p.para("In the calculus S has both U and V. Conversion and projection type S S at O. For an ordinary candidate model let N denote all strongly normalizing terms. Set")
    p.math("X = N → N → N       Y = N → N       Z = (N ∩ N) → N", "P = X → Y → Z                W = (N → Y) → (X ∩ N) → Z", size=11.6)
    p.para("In V give both copies T(N,N,N,N) = P. In U give both T(X,Y,Z,N) = P → W. Assign R = P, L = P → W, O = W. Thus U = L and V = R by idempotence, and L = R → O. Soundness proves safety for every typing here. A different interpretation covers all S,K trees on pages 21 to 26.")
    finish(p, [("Tests", [("S type", lean("SProbe/Source","S_typed")), ("Fresh marks", lean("SProbe/Source","Free")), ("Two inputs", lean("SProbe/Source","twice")), ("G", lean("SProbe/Source","G_passes")), ("Failure at I", lean("SProbe/Target","obstruction"))]),
               ("Tree", [("Equations", lean("SProbe/Tree","tree")), ("Loop", lean("SProbe/Target","tree_failure")), ("Exclusion", lean("SProbe/Tree","excluded")), ("Model", lean("SProbe/Tree","solved")), ("Theorem", lean("SProbe/Tree","separation"))])])

    p = Page(pdf, 21, "Proof I   /   the reduction", "A tree as a list of equations", links)
    p.para("For every application tree M with leaves S and K, we can print a finite list E(M) that is safe exactly when M strongly normalizes. Two copies at each leaf suffice, however often reduction duplicates that leaf.", lead=True)
    p.math("S = λf g x.f x (g x)                    K = λx y.x",
           "T(A,B,C,D) = (A → B → C) → (D → B) → (A ∩ D) → C",
           "J(A,B) = A → B → A", highlight=True)
    p.para("Safety quantifies over every term at any type in any context under the equations. We use pure lambda terms, full β including under binders and system D as on page 1. Application trees here are closed and fully expanded as lambda terms.")
    p.heading("The printer")
    p.para("Give each node a fresh atom. Write X ≤ Y for the one equation X = X ∩ Y. At an application with function, argument and parent atoms f,u,v print f ≤ u → v. At a leaf q print U ≤ q. Here U is the meet of two copies of T for S, or J for K. Use fresh atoms for the parameters in each copy, distinct even across leaves.")
    p.para("Ordinary lookup and application give S and K the stated types. Pair the two typings at a leaf, convert and project. At each application convert the function, project the arrow and apply. Thus M has its root type. If it can run forever, the theory is unsafe.")
    p.heading("Two worked inputs")
    p.para("Abbreviate S K K by I and S I I by D, expanding the tree each time. I (I K) gives thirteen equations. I has X → X for every X. Indeed type S with a single input x at X for both uses and take the two K arguments at X → (X → X) → X and X → X → X. Thus I (I K) is ordinarily typable and strongly normalizes. By the theorem all thirteen equations together are safe.")
    p.para("D D gives twenty-seven equations. I reduces to λx.x, hence D reduces to δ = λx.x x. Now D D reaches δ δ, a one-step cycle. Its theory is unsafe.")
    p.heading("The hard direction")
    p.para("Suppose M strongly normalizes. Take an ordinary typing. It may demand many types at a single leaf. Give each demand its own binary choice in an infinite table of simultaneous typings of a term. Old choices remain fixed while the two copies of a leaf are tested together. Every row must still take part, even for an argument that will be erased.")
    p.para("Pages 22 and 23 prove the test laws. Page 24 supplies all demands from the typing of M and proves safety for every typable term. The binary choices are used only in the proof. The printer needs no typing or termination bound. This reduction concerns recognizing unsafe inputs. The opposite question was answered on pages 1 to 3.")
    finish(p, [("Tree", [("Syntax", lean("Cube/Tree","Tree")), ("Equations", lean("Cube/Tree","Tree.code")), ("Typing", lean("Cube/Tree","Tree.typed")), ("Equivalence", lean("Cube/Safety","Tree.safe_iff"))]),
               ("Examples", [("Nested", lean("Cube/Controls","nested_safe")), ("Reduction", lean("Cube/Controls","D_path")), ("Both lists", lean("Cube/Controls","controls"))])])

    p = Page(pdf, 22, "Proof I   /   synchronized tests", "One term in every row", links)
    p.para("A row is an infinite string of bits. A column F assigns a type to each row using only a fixed finite prefix. A region is any set decided by such a prefix. A cylinder at depth n fixes the first n bits, leaving bit n free, starting at 0.")
    p.para("Use o for ordinary atoms. Keep distinct pairs of marked letters, one pair per parameter of each leaf. At every depth assign an ordinary type over o to each pair. These assignments cycle through a finite schedule. For a cylinder at depth n, the test for a pair a₀,a₁ asks for a₀ or a₁ according to bit n throughout that cylinder. Its value is the type assigned to the pair at n.")
    p.heading("When F exposes an arrow G → H")
    p.para("Select a component in each row by zero or more outer meet projections of F. These choices must form one column Z. Require the following at every row r, always with the same Z. Either Z(r) is G(r) → H(r), or Z passes a pair test on an entire cylinder containing r and G(r) → H(r) is a component of its value.")
    p.para("Let P(F) contain the strongly normalizing terms satisfying every exposed arrow P(G) → P(H), using the ordinary candidate arrow with renamings. Give o height zero, each mark height above all scheduled types, meets the maximum height and arrows one more than the maximum. Both column heights decrease strictly, taking the maximum over the finitely many row values. So P is defined and is a reducibility candidate by intersection. A column of literal arrows exposes just its displayed arrow.")
    p.para("Concretely P(G) → P(H) requires strong normalization and that every renaming of the function takes each input in P(G) into P(H). Use the candidates on page 11. Neutral expansion means that a term other than a λ belongs whenever all its immediate reducts belong.")
    p.heading("What an intersection requires")
    p.para("On any region put X ∩ Y, leaving arbitrary entries elsewhere. Membership is equivalent to membership for every finite-prefix choice of one side there. Projections only remove exposures. Conversely fix an exposure. Choose a side supplying Z in each row, preferring the left if possible. Z cannot itself be a meet. The choice uses only a finite prefix and preserves every test on the same cylinders.")
    p.para("Write X ⊑ Y if changing X to Y throughout any region, in any surrounding column, preserves membership. Then meet is a greatest lower bound. The projections were just proved. If W ⊑ X and W ⊑ Y, fix any choice of sides. Replace W by X on the first region and by Y on the remaining one. The second replacement permits the changed surroundings. All choices work, so W ⊑ X ∩ Y.")
    p.para("Membership for the two constant choices alone would miss a mixed arrow. Take an arrow on the first half of the rows and o elsewhere, then reverse the halves. Only the mixed choice can select that arrow everywhere.")
    finish(p, [("Rows", [("Columns", lean("Cube/Rows","Field")), ("Tests", lean("Cube/Tests","Expose")), ("Height", lean("Cube/Tests","Expose.down")), ("Candidate", lean("Cube/Meaning","interp"))]),
               ("Meets", [("Choices", lean("Cube/Change","choose_meet")), ("Replacement", lean("Cube/Change","Change")), ("All regions", lean("Cube/Order","Refines")), ("Bound", lean("Cube/Order","Refines.both"))])])

    p = Page(pdf, 23, "Proof I   /   fresh choices", "How two copies serve many calls", links)
    p.heading("Arrow laws in arbitrary surroundings")
    p.para("An exposed arrow uses the literal domains and results wherever the column already consists of arrows. No pair test can cross such a row. Changing those arrows therefore leaves the other rows of that exposure untouched. To pass the new exposure from the old one, take an input satisfying the new domains. Transfer it to the old domains, apply, then transfer the old results to the new. This proves contravariance and covariance. It works even for implications valid only on one entire specified cylinder.")
    p.math("(X → Y) ∩ (X → Z)  ⊑  X → (Y ∩ Z)")
    p.para("For an exposure on the right take its input. To obtain any choice of the two results, select the corresponding arrows on the left row by row. The domains agree and other rows keep their exposures. Apply and use the meet law. These are semantic laws only. In particular they add no type conversion rule.")
    p.heading("A single demand")
    p.para("On a depth n cylinder put a₀ or a₁ according to bit n. Call this column on the cylinder a*. We can interchange a* and its scheduled value A there in arbitrary surroundings. A test overlapping this cylinder must use bit n. A proper subcylinder sees bit n fixed. A proper ancestor prescribes a constant letter here. Both are impossible since the two letters differ. Intersecting cylinders are nested.")
    p.para("Thus the only possible test on a* uses the whole cylinder and its own pair. Its arrow choices are exactly the projections available from A. In either direction replace the chosen components on this cylinder accordingly. No outside test is disturbed, since A is unmarked. This interchange requires the entire cylinder.")
    p.para("For S we also need to pass from A ∩ D to a* ∩ d*. Any exposure of the latter must test one pair on the whole cylinder. The same depth argument works because the two sets of letters at bits 0 and 1 are disjoint. Either pair gives projections available from A ∩ D. This is the direction needed at the negative occurrence, the domain of the last arrow.")
    p.para("For example, let one use select bit 0 and a later one bit 1. Their columns show 00, 01, 10, 11. An older argument can agree on the first and last rows but cannot impersonate the new mark on both middle rows. Keeping only 00 and 11 would lose this distinction.")
    p.heading("Use the two printed copies")
    p.para("Select the copy indicated by bit n. The arrow laws and the preceding whole-cylinder implications give the scheduled T or J there. To meet one request on an arbitrary region, choose a scheduled depth beyond its defining prefix. The region is a finite union of whole cylinders at that depth. Select copies by projection and transfer on one cylinder at a time. Thus U from page 21 implies each scheduled instance under ⊑, hence also their meet.")
    finish(p, [("Laws", [("Arrows", lean("Cube/Change","Change.arrow")), ("Distribution", lean("Cube/Order","Refines.dist")), ("Depth", lean("Cube/Letters","match_depth")), ("Meet", lean("Cube/Letters","accept_meet"))]),
               ("Copies", [("S", lean("Cube/Copies","s_instance")), ("K", lean("Cube/Copies","k_instance")), ("Any region", lean("Cube/Copies","specialize")), ("Schedule", lean("Cube/Jobs","schedule_exists"))])])

    p = Page(pdf, 24, "Proof I   /   soundness", "From one typing to safety", links)
    p.heading("Read the ordinary derivation")
    p.para("Replace ordinary atoms by o. At an application typed V collect its final application rules below meet rules. Each gives typings F,U of the children with F ⊑ U → V for that conclusion. At a pairing take the meet of the two function types and the meet of the two input types. Each old arrow still works on that input. Distribution gives the desired result meet. Projection uses covariance. Thus choose one ordinary typing per child and continue recursively.")
    p.para("At a leaf strip the abstractions. For a fixed prefix of argument types, take the meet of the lists of instances supplying two result requests. Distribution once per arrow supplies the meet of the results. Projection uses covariance. Hence it suffices to handle the separate introductions, extending the prefix at each λ. For K with x,y declared at X,Y, use J(X,Y). Each result type derived for x follows from X by the meet laws.")
    p.para("For S let F,G,H declare f,g,x. Consider a final application giving Z from f x at B → Z and g x at B. Then F ⊑ H → B → Z and G ⊑ H → B. Indeed for a variable applied to x, each application premise uses projections or meets from their declarations. Use variance and combine results as above. So T(H,B,Z,H) implies F → G → H → Z. Take all such requests.")
    p.para("Cycle through all these requests, one leaf instance per depth. Give other pairs arbitrary bounded ordinary values. Interpret each node atom by its requested type, replacing ordinary atoms by o, and keep all parameter letters fixed. Extend through both constructors. The application calculation and page 23 give X ⊑ Y at each printed inclusion. Hence X and X ∩ Y imply each other. Congruence follows by the meet and arrow laws.")
    p.heading("A simultaneous substitution lemma")
    p.para("Use a finite-prefix family of typings of the same term, with contexts and conclusions varying by row. If a substitution gives each variable a member of P of its declaration column after translation, the substituted term belongs to P of the translated results.")
    p.para("Induct on the term. Strip final meet rules and conversions. It suffices to handle every finite-prefix selection of conclusions of the syntax rules. On regions with fixed context and conclusion use induction on the stripped rules to restore them. At pairing consider every finite-prefix split and apply the meet law. Pages 25 and 26 give the full argument, including the order of restoration.")
    p.para("Lookup uses the hypothesis. Application uses the literal arrow and both inductions. For abstraction rename the substitution and extend it by any input in the domain candidate. Apply body induction and candidate abstraction, which uses normalization of the input even if erased. For clarity, testing on a variable proves that the body normalizes. For any offered input the contractum belongs by induction. Restore the redex by neutral expansion and induction on reductions of body and input. A constant family and identity substitution prove safety.")
    finish(p, [("Requests", [("Distribution", lean("Cube/Ordinary","from_seeds")), ("S", lean("Cube/Ordinary","s_request")), ("Application", lean("Cube/Ordinary","both_inputs")), ("Nodes", lean("Cube/Safety","Tree.realized"))]),
               ("Typing", [("Mixed rules", lean("Cube/Lift","across")), ("Induction", lean("Cube/Sound","simultaneous")), ("Safety", lean("Cube/Sound","Sound.safe")), ("Theorem", lean("Cube/Safety","Tree.safe_iff"))])])

    p = Page(pdf, 25, "Proof I   /   details", "Why replacements compose", links)
    p.heading("The recursion on columns")
    p.para("Write Part(X,Y) for zero or more outer meet projections. For finite-prefix columns F,G,H, exposure means there is one finite-prefix Z with Part(F(r),Z(r)) everywhere. For every r, writing B = G(r) → H(r), require either Z(r) = B or a pair i and depth n such that")
    p.math("Z(s) = mark(i, s(n))  for all s agreeing with r below n,     Part(value(n,i), B).")
    p.para("Take h strictly above the heights of all ordinary values used, and give each marked atom height h. Projection never increases height. In the second case B has height below h, the height of Z(r). Thus 1 + max(height G(r), height H(r)) is at most the height of F(r) in either case. Take maxima over rows, separately for G and H. They exist because each column has finite range. This justifies exactly the following recursion, with the arrow on page 22.")
    p.math("P(F) = SN ∩ { m  |  m belongs to P(G) → P(H) for every exposed G → H }")
    p.para("The intersection with SN also covers no exposures. Closure under steps and renaming holds componentwise. For an arrow use composition of renamings and that each step renames to a step. Conversely every step after renaming comes from a step before it, by inspecting the redex. For neutral expansion take a non-lambda f whose reducts belong. Test a renamed f on u by induction on reductions of u. There is no root step. A step in f uses the hypothesis and a step in u uses closure and induction. Neutral expansion of the result candidate applies. All reducts of f normalize, so f does too.")
    p.heading("Arbitrary surroundings and repeated uses")
    p.para("Write C[U,X] for overwriting C by X on U. All finite joins, intersections, differences and overwrites use at most the maximum of the participating prefix lengths. Two changes on U compose through C[U,Y]. Changes on disjoint pieces compose by changing one piece with the others fixed. For overlapping regions split into disjoint pieces, retaining the prescribed order on the overlap. This splitting applies to laws valid on every region. A law restricted to a whole cylinder must be used on that cylinder intact.")
    p.para("For a marked choice on a whole cylinder, flip the larger of the proposed and actual bit indices. If they differ, both prefixes stay fixed and just one required bit changes. This contradicts injectivity of the letter and bit encoding. Equal depths force the same cylinder and a single pair on it. Thus a mixed choice of two different pairs within this cylinder fails the test. An outside witness cannot cross its boundary, even if the same letters occur outside. In the ordinary replacement no marked component exists there.")
    finish(p, [("Recursion", [("Witness", lean("Cube/Tests","Match")), ("Rank", lean("Cube/Tests","rank")), ("Arrow", lean("Candidates","arrow")), ("Meaning", lean("Cube/Meaning","sat_iff"))]),
               ("Replace", [("Compose", lean("Cube/Change","Change.trans")), ("Join", lean("Cube/Change","Change.join")), ("Outside", lean("Cube/Letters","accept_marks")), ("Equality", lean("Cube/Lift","Sound.equal"))])])

    p = Page(pdf, 26, "Proof I   /   details", "How to restore the last rules", links)
    p.heading("One assignment and one schedule")
    p.para("Assign an application its requested result. After combining requests as on page 24, its two children each have one typing. Their assignments use disjoint consecutive preorder intervals and work for any values outside those intervals. Join them and use the root calculation. Put the node at 16j+15 and its parameter letters at 16j+1 through 16j+8. Translation fixes the letters. Each request specifies all parameters of one leaf at once. Repeat the concatenation of the finite request lists with a default entry. A request at position i in a period of length d recurs at i+dk for every k. Thus every finite set of lower bounds on its next use can be met.")
    p.para("The implications for individual occurrences in T and J hold on the same whole cylinder. Apply arrow variance from the inside out with the required sign at each occurrence, using the special meet implication on page 23. Then pass to arbitrary regions as there. Mutual inclusion on all regions is transitive and preserved by both constructors, by variance and the meet law. Induction on the equality proof now gives both implications for every conversion, even with repeated occurrences.")
    p.heading("Lifting lemma")
    p.para("Fix a substituted subject. Call a column good if the subject belongs after translation. At row r let S(r) be the set of conclusions obtainable by a final syntax rule with its premises derivable. Induction on the given derivation puts its conclusion in the closure of S(r) under pairing, projections and conversions. Both S and the conclusion depend on a finite prefix, since the whole context and conclusion do.")
    p.para("Say a target on U follows if, in every surrounding column, goodness for all replacements on U by finite-prefix selections from S implies goodness for the target. This property joins across disjoint regions V,W. Fix any selection on V. All completions on W work, so restore W. Now every selection on V works with W restored, so restore V.")
    p.para("On a region with S and target constant choose one closure proof. Induct on it for every subregion. A syntax conclusion is an allowed selection. Projection and conversion use contextual inclusion. For pairing, split by any finite-prefix choice of a side. Join the two induction results on these pieces. The meet law gives the target since every choice works. Join the finitely many constant regions. This needs no bound on heights of previously chosen derivations.")
    p.para("In each syntax case of page 24 choose one witness per distinct context and selected conclusion. This gives finite-prefix premise columns. At abstraction a body step commutes with substitution. An argument step gives zero or more steps in the contractum, one per copy. Hence closure supplies the smaller contracta in the neutral expansion argument even with erasure or duplication.")
    finish(p, [("Lifting", [("Statement", lean("Cube/Lift","Force")), ("Join", lean("Cube/Lift","Force.join")), ("Pair", lean("Cube/Lift","Force.pair")), ("Closure", lean("Cube/Lift","seeds"))]),
               ("Witnesses", [("Selection", lean("Cube/Sound","Field.choose")), ("Binders", lean("Candidates","abstraction")), ("Period", lean("Cube/Jobs","schedule_exists")), ("Nodes", lean("Cube/Safety","Tree.realized"))])])
    p = Page(pdf, 27, "Proof J   /   the opposite question", "Failures cannot all be recognized", links)
    p.para("No program accepts exactly the unsafe finite equation lists. Even on lists printed from S,K trees, every program that only accepts genuine failures misses at least one.", lead=True)
    p.para("Use D with full β (page 1). The open-term lemma on page 34 uses finite branching (page 4) and head expansion (page 6).")
    p.heading("Why a terminating computation matters")
    p.para("For each register program Q we compute a list E from n, safe exactly when Q accepts n. A successful run gives a finite witness. A closed lambda term searches for one. If it finds one, every reduction terminates, even reductions in parts of the term the search discards. If none exists, there is an infinite reduction.")
    p.math("Q accepts n    ⇔    M N(n) strongly normalizes    ⇔    E is safe", highlight=True)
    p.para("Here M depends only on Q. N(n) is a Church numeral, written as n successors on zero. Page 28 translates both terms separately into S,K trees, preserving strong normalization in both directions. Apply the first tree to the second. Pages 21 to 26 turn that tree into E and exclude every unintended divergent typing on the safe side. Pages 29 to 31 verify the search. Pages 32 to 34 detail the model, substitution, printer and head paths. In particular nonacceptance reduces to unsafety.")
    p.heading("One input gives a contradiction")
    p.para("Suppose R accepts just the unsafe lists, using the codes on page 3. For any left tree t let h(t) pair its node count with the code of its equation list starting at node 1. There is a single primitive recursive function F such that F(h(t)) prints the code for t applied to the translated numeral N(h(t)), starting at node 0. Page 28 proves this without having to reconstruct t.")
    p.para("By page 3 take Q that runs R on F of its input. Only now form its simulator M, put t equal to the translation of M, and take n = h(t). The left tree was fixed before choosing n. For this n the list E above has code F(n). Hence")
    p.math("Q accepts n    ⇔    R accepts F(n)    ⇔    E is unsafe",
           "⇔    Q does not accept n.", highlight=True)
    p.para("This contradiction uses only valid inputs. It concerns existential finite acceptance. The ordinary equivalence with algorithms is on page 4. Neither safety nor its complement is recognizable. Pages 35 to 45 give the exact complexity. Recognition of unsafe singletons remains separate.")
    p.para("If the test on page 16 were complete, enumerating all its certificates would recognize every unsafe list. Therefore some unsafe list has no such witness for any typable term. This existence proof uses ordinary enumeration and supplies no particular list.")
    finish(p, [("Lean", [("Simulation", lean("SNDiag/Conflict","simulation")), ("Reduction", lean("SNDiag/Conflict","reduction")), ("Diagonal", lean("SNDiag/Conflict","conflict")), ("Theorem", lean("SNDiag/Conflict","no_unsafe_recognizer"))]),
               ("Limits", [("Trees", lean("SNDiag/Conflict","no_tree_recognizer")), ("Missed", lean("SNDiag/Conflict","missed")), ("Certificate", lean("Loops/Check","certificate_iff")), ("Safety", lean("Counter/Diagonal","no_recognizer"))])])

    p = Page(pdf, 28, "Proof J   /   exact translation", "From lambda terms to finite lists", links)
    p.heading("Eliminate abstractions inside out")
    p.para("Keep variables and applications. For each λx.b translate the body first and abstract x using Curry’s rules in the following order, with I written S K K. Use fresh names to avoid capture. In de Bruijn notation the older indices decrease by one.")
    p.math("[x](f u) = S ([x]f) ([x]u)         [x]x = S K K         [x]c = K c",
           "The last clause is for a different variable, S or K.", highlight=True, size=12.1)
    p.para("Expand S and K as lambda terms. Then [x]b applied to the new x reduces to b by induction. For an application use the S contraction and both inductions. Also [x]b reduces to λx.b. For an application the first two contractions expose the abstraction, then use the preceding fact under it. At the leaves contract S K K to I or contract K c. Thus the translated term reduces to the original. In particular divergence is preserved.")
    p.heading("Ordinary typing goes forward")
    p.para("If b has type B with x declared at A, then [x]b has type A → B without x. For x itself give the first K type A → (A → A) → B by weakening the given typing of x. Give the second K type A → A → A. Use S at (A → (A → A) → B) → (A → A → A) → A → B. This type follows by two applications in its body. For another leaf remove the unused declaration and use K.")
    p.para("For f u let F and U be their brackets. Every typing used for f or u can be replaced by one of F x or U x by induction. Replay application and the outer meet rules. This types λx.F x (U x) at A → B. Undo the two head steps from S F U using page 6. Each bracket has a typing in the original context, since at least one application rule occurs. Thus the erased arguments needed for expansion are available. Induction on typing now preserves every ordinary result. Ordinary completeness and soundness give preservation of strong normalization. Closed terms translate to actual trees.")
    p.heading("Printing the same input")
    p.para("For starting node i an application prints its equation, then the left list at i+1, then the right at i+1 plus the left size. For any fixed tree this is primitive recursive in i by the type and list operations on page 3. At the outer application take i = 0 and use the count and the complete left list from the header.")
    p.para("For the right list starting at j put d = 1 plus the size of the translated successor. Print translated zero at j+nd. After k rounds we have numeral k at j+(n−k)d. For k below n, move back d, prepend the application and the fixed successor list at the new offset plus one. Induction gives the asserted list at j. This bounded iteration also works at n = 0.")
    finish(p, [("Bracket", [("Curry via Czajka, p. 2", CURRY), ("Reduction", lean("Bracket/Reduction","compile_steps")), ("Types", lean("Bracket/Typing","bind_type")), ("Closed", lean("Bracket/Transfer","reduction"))]),
               ("Print", [("Fixed", lean("Suffix/Fixed","fixed")), ("Offsets", lean("Suffix/Code","move")), ("Numeral", lean("Suffix/Code","numeral")), ("Header", lean("Suffix/Code","printer")), ("Join", lean("SNDiag/Family","junction"))])])

    p = Page(pdf, 29, "Proof J   /   finite witnesses", "Which choices make a run accept?", links)
    p.para("Start at location 1 with n in register 0 and all other registers zero. A finite path to location 0 accepts. The path may choose any enabled outgoing edge. Use the program’s list order and count edges from zero. A tick is one bounded attempt to execute an edge.", lead=True)
    p.heading("One number for the whole path")
    p.para("Let k be both the code of the choices and the number of ticks allowed. A tick reads the first projection of the current code as an edge index. It replaces the code by the second projection. Take the indexed edge if it exists, starts at the current location and is enabled. Otherwise keep the state unchanged. Once at 0 stay there. Define T(n,k) to be the location after exactly k ticks. Projections are total, even on numbers outside the pairing image.")
    p.math("Q accepts n    ⇔    there exists k with T(n,k) = 0", highlight=True)
    p.para("For the reverse direction induct on the tick budget from an arbitrary state. At budget zero success means we are at 0. Otherwise use the run for the remaining ticks. Either the state stayed put or we may prepend the chosen enabled edge. No assumption that k is a legal list code enters this direction.")
    p.para("Forwards induct on a finite accepting run. At 0 use code 0 with any budget. For a first edge of index i and tail code t use k = 1+(i+t)²+i. Its projections are i,t and k exceeds t. Thus any budget at least k leaves enough ticks for the induction. This also handles edges leaving the accepting location, where we can stop immediately.")
    p.heading("An input with a dead end")
    p.para("From 1 the first edge increments register 0 and goes to 2, with no outgoing edges there. The second tests register 0 for zero and goes to 0. A third edge increments from 0 to 1. At input 0, code 1 chooses the first edge and gets stuck. Code 3 chooses the second. The two remaining ticks stay at 0. Code 2 is malformed. Its first projection is zero, so the program again goes to 2. The empty program and a single disabled decrement have no accepting path at input 0. Thus testing only the first branch could give the wrong answer.")
    p.heading("Why the test is primitive recursive")
    p.para("Choose b above all registers named by this fixed program. Store the first b registers as a nested pair list in decreasing index order. Projection at a fixed index needs only finitely many projections. Rebuild the list with one entry changed for increment or enabled decrement. Each zero test or equality uses the arithmetic of page 3. Scan the fixed edge list by nested cases. Pair the remaining choices, location and list into one accumulator. Start from the actual input and iterate this tick k times. Induction identifies the accumulator after each tick. Only configurations produced by the test itself need decoding.")
    finish(p, [("Machine", [("Execution", lean("Choices/Run","run")), ("Sound", lean("Choices/Run","sound")), ("Complete", lean("Choices/Run","complete")), ("Fork", lean("Choices/Test","controls"))]),
               ("Cost", [("Registers", lean("Choices/Storage","write_reg")), ("Iteration", lean("Suffix/Iteration","count_up")), ("Program", lean("Choices/Test","primitive")), ("Exact test", lean("Choices/Test","exact_test"))])])

    p = Page(pdf, 30, "Proof J   /   primitive recursion", "Church iteration with a proof invariant", links)
    p.heading("A head step we may reverse")
    p.para("Call a head step admissible when its contracted argument strongly normalizes. It may have any trailing arguments. If the target strongly normalizes, type it by ordinary completeness, type the contracted argument separately and merge contexts. Head expansion on page 6 gives an ordinary typing of the source, hence strong normalization. This covers reductions in all positions. A predicate is stable here when it implies strong normalization and is closed backwards under these steps.")
    p.math("Z = λf z.z              U = λm f z.f (m f z)              N(0) = Z",
           "N(i+1) = U N(i)", highlight=True)
    p.para("Say m represents i if the following holds for every sequence of stable predicates P and every strongly normalizing f taking P(j) to P(j+1) by application. For any z in P(0), the term m f z belongs to P(i). This predicate on m is stable. To get normalization take all P(j) equal to SN and f,z variables. A variable applied to normalizing arguments normalizes, and every subterm of a normalizing term does too. Backwards closure appends f and z to the head step. Z represents zero and U takes representatives to successors, by reversing the displayed head contractions. Their arguments all normalize.")
    p.heading("Carrying the index and the accumulator")
    p.para("Write pair x y for (λx y h.h x y) x y. Say p represents (i,a) when for every stable P and normalizing h, if h x y belongs to P for all representatives x of i and y of a, then p h belongs to P. Pairing representatives works by expansion. Taking h = Z returns the second component as a representative. This gives normalization of p. Backwards closure follows by appending h, so the pair predicate is stable.")
    p.para("Compile a primitive expression to an open term taking representatives for all its free variables. Constants use N, projections use variables, and successor uses U. For a loop of length l starting at a, let B(i,x) be the compiled body with current index i, accumulator x, and the old inputs. Apply the representative of l to the step below and the initial pair of Z and the representative of a. Project the second component with Z.")
    p.math("λp.p (λi x.pair (U i) B(i,x))")
    p.para("At stage j use the predicate for (j,actual accumulator). The body induction sends each representative pair of inputs to the required next pair. The handler normalizes by testing it on canonical numerals and taking a subterm. Thus the pair specification applies. The step normalizes by testing it on the initial pair. Iteration now proves the assertion by induction on the expression, including a loop of length zero.")
    finish(p, [("Lean", [("Expansion", lean("SNDiag/Head","Hop.back")), ("Numerals", lean("SNDiag/Numeral","NatAt")), ("Pairs", lean("SNDiag/Pair","PairAt")), ("Step", lean("SNDiag/Primitive","tick_ok"))]),
               ("Loops", [("Rule", lean("Counter/Machine","Prim")), ("Loop", lean("SNDiag/Primitive","recursor_ok")), ("Representation", lean("SNDiag/Primitive","represent")), ("Readout", lean("SNDiag/Pair","take_second"))])])

    p = Page(pdf, 31, "Proof J   /   unbounded search", "Delay the recursive call", links)
    p.para("A direct recursive branch can diverge even when its result will be discarded. Give the branch a variable r instead. Pass the actual self argument only after the choice.", lead=True)
    p.heading("Select by a finite head path")
    p.para("Take Y = λx y.x and Z = λx y.y. For a representative b of i use b (λu.Z) Y. This reaches Y by admissible head steps at zero and Z at every positive index. Indeed let P(j) say the term reaches the indicated Boolean by zero or more such steps. Both Booleans normalize, so backwards closure makes each P(j) stable. The constant function λu.Z erases a normalizing input and takes P(j) to P(j+1). Now apply the numeral specification. Trailing arguments may be appended throughout.")
    p.heading("A fixed closed term for each program")
    p.para("Let B(n,k) be the open term for the test on page 29, with bound inputs n,k and any further inputs replaced by Z. Parentheses below are meta-notation for substitution. Use I = λx.x and U from page 30. Application associates to the left.")
    p.math("F = λs n k.B(n,k) (λu.Z) Y (λr.I) (λr.r r n (U k)) s",
           "M = λn.F F n Z", highlight=True, size=12.3)
    p.para("Throughout, normalization means strong normalization. Suppose s normalizes and x,y represent n,k. The following path has at least one step, all admissible.")
    p.math("F s x y   →*   I    if T(n,k) = 0,     otherwise   s s x (U y).", size=12.1)
    p.para("The first three arguments normalize. The selected Boolean has two more arguments, the continuations, and then s. Both continuations normalize. For the recursive one, its body has variable head and normalizing arguments, including U y. The recursive continuation duplicates its own input only when it receives s. The resulting term need not normalize.")
    p.para("To prove that F itself normalizes, first take s to be a variable and both inputs Z. Either endpoint normalizes. Reverse the path and take the subterm F. Now s may be F. Starting from M N(n), each failed round reaches the next round with exactly N(k+1). A finite witness therefore implies full strong normalization by reversing finitely many admissible steps from I. With no witness, concatenate the nonempty rounds to obtain an infinite reduction. Equivalently, induction on accessibility forces a successful round.")
    p.para("This completes the proof on page 27. Urzyczyn’s 2003 paper already describes strong normalization for computations on Church numerals. Here we verify the simulation directly for these registers and combine it with the reduction to finite ground equations.")
    finish(p, [("Search", [("Choice", lean("SNDiag/Choice","choose_path")), ("Round", lean("SNDiag/Search","round_move")), ("Function", lean("SNDiag/Search","worker_sn")), ("Closed", lean("SNDiag/Search","entry_closed"))]),
               ("Proof", [("Exact search", lean("SNDiag/Accept","search_iff")), ("Success", lean("SNDiag/Accept","at_two")), ("Failure", lean("SNDiag/Accept","never")), ("Urzyczyn, abstract", URZY)])])

    p = Page(pdf, 32, "Proof details   /   columns", "Why outside tests survive", links)
    p.heading("All choices use one column")
    p.para("Fix the schedule. All columns and regions below have finite prefix bounds. Use C[U,X] as on page 25, with a type standing for a constant column. Write D(n,r) for the rows agreeing with r below n. Define Match(Z,r,n,i) by requiring Z(s) = mark(i,s(n)) for every s in D(n,r). Define E(F,G,H) by the existence of a single Z such that for every r, Part(F(r),Z(r)) and, writing B = G(r) → H(r),")
    p.math("Z(r) = B   or   ∃ n,i. Match(Z,r,n,i) and Part(value(n,i),B).", size=11.8)
    p.para("Thus P(F) consists of m in SN such that for all G,H with E(F,G,H), all renamings ρ and all u in P(G), (ρm) u belongs to P(H). This is induction on the height on page 25. Write Change(U,X,Y) when the following inclusion holds for every C. Write X ⊑ Y when it holds for every U as well.")
    p.math("P(C[U,X]) ⊆ P(C[U,Y])", highlight=True)
    p.heading("Transporting an exposure from right to left")
    p.para("To prove inclusion, take any exposure of the new column. Retain its G,H and construct a witness for the old one. At a projection compose the two projection paths by induction on the first. The witness Z is unchanged. Conversely at a meet choose a side supplying Z, breaking ties to the left. In each row Z is a mark or an arrow, so the path took a side. The side depends only on the prefixes of Z and the two operands. The witness itself stays fixed. This proves the all-choices equivalence, even if the chosen sides cut through a test cylinder. Page 22 then gives the greatest lower bound by two successive changes.")
    p.para("For a marked replacement let U = D(n,q). Suppose Z on U consists of marks of bit n, possibly of different pairs. A test from outside r with witness D(j,r) meeting U would give a row t in both. On their intersection bit j equals bit n by injectivity. If j differs from n, flip bit max(j,n) of t. The new row still belongs to both cylinders and the bits now differ. Thus j = n, forcing r into U, a contradiction.")
    p.para("Inside U this same proof forces depth n and one pair throughout U. In moving from an ordinary meet to a marked meet replace Z on U by G → H, a component of that ordinary meet in each row. Conversely for one pair, a witness over its ordinary value can only select literal arrows there. Replace those by the marked column, with the test at n supplying exactly those arrows. No outside test could meet an ordinary value, which has no marked component. All replacements are finite-prefix overwrites.")
    p.para("On a depth 1 cylinder, if bit 1 selects a on one half and a different pair d on the other, neither test holds. Choosing literal arrows from two copies in different rows is allowed. The mixed case follows directly. If literal rows retain their selected arrows and every test cylinder retains Z throughout, then each old witness remains valid. The side selection preserves Z everywhere, so this applies even when the same exposure uses both kinds of row.")
    finish(p, [("Paths", [("Parts", lean("Cube/Tests","Part")), ("Exposure", lean("Cube/Tests","Expose")), ("Meets", lean("Cube/Change","choose_meet")), ("Order", lean("Cube/Order","Refines.both"))]),
               ("Outside", [("Isolation", lean("Cube/Change","Ready.outside")), ("Depth", lean("Cube/Letters","match_depth")), ("To value", lean("Cube/Letters","realize_letter")), ("To marks", lean("Cube/Letters","accept_marks"))])])

    p = Page(pdf, 33, "Proof details   /   open terms", "Exact premises for substitution", links)
    p.heading("Simultaneous typing lemma")
    p.para("Let v translate atoms to types and commute with both constructors. Assume v(A) ⊑ v(B) and v(B) ⊑ v(A) for each equation A = B. Let Γ,T be finite-prefix columns of entire contexts and types. For a column X write vX for pointwise translation. Fix one open term m and one capture-avoiding substitution σ. Then")
    p.math("for every r,  Γ(r) ⊢ m : T(r) under the equations,",
           "and for every i,  σ(i) ∈ P(v(Γ(−)(i)))    imply    mσ ∈ P(vT).", highlight=True, size=11.8)
    p.para("For congruence induct on equality. The given and reflexive cases hold by assumption and identity. Swap or compose the two inclusions for symmetry or transitivity. At meets project, use the induction results, then pair by the greatest lower bound. At arrows apply the opposite inclusion in the domain and the forward one in the result. To see this on U, take an exposure of the new column. On U its witness consists of literal arrows, hence no outside test overlaps U. Restore the old literal arrows there. For any renaming, transfer the offered input by the domain inclusion, apply the old exposure, and transfer the output by the result inclusion.")
    p.para("Induct on m with Γ,T,σ arbitrary. At each row induction on the typing derives the conclusion from the syntax rules by pairing, projection and conversion. For a conversion use the equality induction in the current surrounding column. For a projection use Part. For a pairing restore each finite-prefix split by the disjoint join on page 26. For each split the induction on the first premise is valid on its piece with the other piece still filled arbitrarily. The second premise is then usable for that changed surrounding column. This covers every choice, so the all-choices law applies. It remains to treat a column of syntax conclusions.")
    p.para("At variable i that column is Γ(−)(i) by lookup, so the environment premise gives the result. At f u choose, for each distinct context and conclusion t, one A with f typed A → t and u typed A. This defines a column with a finite prefix bound. Apply both inductions with the same σ and then the literal arrow at identity renaming. For λx.b similarly choose one domain A and result B per case, so T = A → B. Given ρ and u in P(vA), substitute u for x and ρσ(i) for each old variable. The context becomes Γ extended by A. Closure under renaming validates all old declarations. Body induction gives the contractum in P(vB).")
    p.para("Taking the fresh variable and shifting the old images first proves body normalization. For any offered u restore the redex by induction on body and argument reductions as on page 26. With zero occurrences of x the smaller argument leaves the contractum unchanged. With several, reduce all copies. This proves the literal arrow. A constant Γ,T and σ(i) = i give safety for arbitrary typings.")
    finish(p, [("Rules", [("Congruence", lean("Cube/Lift","Sound.equal")), ("Arrow", lean("Cube/Change","Change.arrow")), ("Cast", lean("Cube/Lift","Force.cast")), ("Restore", lean("Cube/Lift","across"))]),
               ("Typing", [("Extend", lean("Cube/Sound","Realize.extend_env")), ("Abstraction", lean("Candidates","abstraction")), ("Substitution", lean("Cube/Sound","simultaneous")), ("Safety", lean("Cube/Sound","Sound.safe"))])])

    p = Page(pdf, 34, "Proof details   /   computation", "The header and the search path", links)
    p.heading("A total numerical definition")
    p.para("Use L(x,y) = 1+(x+y)²+x. At input w put u = w−1, s = floor(√u), first(w) = u−s² and rest(w) = s−first(w), truncating all subtractions at zero. Write a(j) for atom 16j+15. At an application starting at i with right child at j let R(i,j) be the code of the pair X, X ∩ (a(j) → a(i)) with X = a(i+1). Write C(t,i) for the encoded list of t at i. Put p(r,b) = atom 16i+2r+1+b. For S use W(b) = T(p(0,b),p(1,b),p(2,b),p(3,b)) and for K use W(b) = J(p(0,b),p(1,b)) as on page 21. At a leaf take X = W(0) ∩ W(1). Use type codes from page 3 and ++ for coded append.")
    p.math("C(leaf,i) = L(L(code(X), code(X ∩ a(i))), 0)",
           "C(f u,i) = L(R(i,j), C(f,i+1) ++ C(u,j)),       j = i+1+size(f).", size=11.7)
    p.para("For arbitrary input z put c = first(z), x = rest(z), j = 1+c. Let t₀,t₁ translate zero and successor, d = 1+size(t₁). Compute a₀ = C(t₀,j+zd). For k from 0 to z−1 put i = j+(z−k−1)d and compute")
    p.math("a(k+1) = L(R(i,i+d), C(t₁,i+1) ++ a(k))",
           "F(z) = L(R(0,j), x ++ a(z)).", highlight=True, size=12.1)
    p.para("List append reverses its first list and prepends its entries in that order to its second. Bound each pass by the code of the list it reads. Keep the accumulator fixed when the remainder is empty. Each valid nonempty tail is smaller. Page 3 supplies the bounded arithmetic. On junk keep the total output of those operations. For z = h(t), x = C(t,1). Induction on k gives a(k) = C(translation of N(k), j+(z−k)d), proving the required code equation.")
    p.heading("Why the head path can be reversed")
    p.para("For every raw m, including open terms, strong normalization is equivalent to existence of some context and type in D with no equations. For completeness induct on maximum reduction length (page 4), then size. Proper subterms have no greater length, since their steps lift. A variable spine can take any result by typing its arguments and merging contexts. Under λ type the body and abstract its first declaration. At a head redex type the immediate contractum by shorter length and the argument by smaller size. Undo the head step by page 6. Soundness follows from candidates with every atom interpreted by SN.")
    p.para("In a round the three outer contractions consume s,x,y. Numeral representation with the path predicate of page 31 gives a finite sequence of admissible steps to the Boolean, including at index zero. Its two contractions consume the two normalizing continuations. The selected continuation consumes s. To avoid circularity take s a variable first. The reversals give SN of F s Z Z and any reduction of its subterm F lifts to this application. Thus F is available as a normalizing argument in all actual rounds. The entry contraction consumes N(n), also normalizing.")
    finish(p, [("Codes", [("List fold", lean("Counter/ListCode","fold_left")), ("Append", lean("Counter/Folds","appended")), ("Application", lean("Suffix/Fixed","app_code")), ("Suffix", lean("Suffix/Code","numeral"))]),
               ("Steps", [("Ordinary D", lean("Complete","ordinary_iff")), ("Expansion", lean("Complete","root")), ("Select", lean("SNDiag/Choice","pick")), ("Descent", lean("SNDiag/Accept","descent"))])])
    p = Page(pdf, 35, "Proof K   /   main result", "The exact complexity of safety", links)
    p.para("Safety is Π⁰₂-complete. One finite list can ask whether a computation succeeds on every natural number. The list stays fixed. Terms built using it supply the different inputs.", lead=True)
    p.heading("What the theorem means")
    p.para("Let Safe be the natural numbers coding safe finite lists in the calculus on page 1. Other numbers are outside Safe. Use L and its projections on page 34. A set A is Π⁰₂ if there is a primitive recursive test b such that")
    p.math("p ∈ A    ⇔    ∀n ∃k   b(L(p,n), k) = 0.", highlight=True)
    p.para("Lean supplies k in register 0, L(p,n) in 1 and zeros elsewhere. Safe has this form. For every such A there is a primitive recursive f printing genuine lists with p ∈ A exactly when f(p) ∈ Safe. This is many-one completeness. For a given b, the same f works for all p. It reads p in register 0 with all other registers initially zero.")
    p.para("This is the usual hierarchy. Given any computable relation R(p,n,j), take two fixed register programs recognizing its yes and no answers on triples L(L(p,n),j), with complementary answers on all numbers. This step uses ordinary tape and register simulation (page 4). Conversely run both searches for acceptance in parallel. Exactly one succeeds. For totality take R to ask whether program p halts on n within j steps.")
    p.para("Lean checks both directions from here. Pair a successful j with its accepting run certificate (page 29) to obtain k. Conversely decode a triple, evaluate b, and accept on zero for yes or positive for no. The compiler on page 3 gives finite programs. Thus even the version with arbitrary register-decidable relations has the same bound.")
    p.heading("Upper bound by comparing two proofs")
    p.para("For a valid list E, safety says precisely that every subject typable with E is typable without equations. Indeed ordinary D types exactly the strongly normalizing terms, including open terms (pages 11 and 34). Only the subject must agree. For every proposed first proof require an ordinary proof if the first passes. Always require evidence of list syntax. Page 45 gives the numerical test. Page 4 gives a separate path argument.")
    p.heading("A worked family")
    p.para("Accept exactly when k = n and p ≠ n+1. For p = 0 the resulting list is safe, though no bound on k works for all n. For p = 3 the first two calls succeed. Input 2 fails for every k. Two uses of the same composition rule expose that failure (page 36). For p = 1 even input 0 fails. For every proposed cutoff d the parameter d+2 passes the first d+1 inputs and fails the next. The challenge is proving that for p = 0 every other typable term also terminates.")
    finish(p, [("Theorem", [("Definition", lean("Total/Hardness","PiTwo")), ("Completeness", lean("Total/Completeness","pi_two_complete")), ("Valid outputs", lean("Total/Hardness","reduction")), ("Register version", lean("Total/Completeness","register_complete"))]),
               ("Checks", [("Marks, Prop. 17.4", MARKS), ("Equivalence", lean("Total/Matrix","register_iff")), ("Examples", lean("Total/Examples","examples")), ("No bound", lean("Total/Examples","unbounded")), ("Ordinary D", lean("Complete","ordinary_complete"))])])

    p = Page(pdf, 36, "Proof K   /   construction", "One list, every input", links)
    p.para("Fix b. Write N(n) for the Church terms on page 30. There is a closed M with M N(p) N(n) strongly normalizing exactly when b(L(p,n), k) vanishes for some k.", lead=True)
    p.para("Represent L by a Church program Q as on page 30. Abstract its first two inputs in order, filling other variables with zero. After two contractions Q N(p) N(n) represents L(p,n). Representation is stable backwards over both steps since the arguments normalize. Use M = λx y.Search (Q x y), with Search from page 31 for b. The rounds there need only a representative at their first input. A witness gives strong normalization by reversing admissible steps, including the two outer ones. Without one, each round reaches the next in a positive number of steps.")
    p.heading("The finite equations")
    p.para("Translate zero, successor and M N(p) separately to S,K trees Z,U,t by page 28. Put V(0) = Z and V(n+1) = U V(n). Translation preserves application and reflects and preserves strong normalization here. Print the tree lists of pages 21 and 34 consecutively, numbering nodes from 1. Write R,Y,T for their root atoms. Reserve X = atom 15 and o = atom 0. Prepend three equations, abbreviating A = A ∩ B by A ≤ B.")
    p.math("T ≤ X                   C ≤ Y → X → X                   X ≤ R → o",
           "C = meet of two copies of   (a → b) → (b → c) → a → c", highlight=True, size=12.1)
    p.para("Use atoms (1,3,5) and (2,4,6) for (a,b,c). These positions at node 0 are unused. The three equations and first two lists are constant. For t at j print the application row, the fixed tree for M at j+1, then the numeral for p immediately after that tree using the bounded recurrence on page 34 with this new start. Append is primitive recursive. No index in this printer depends on n or a search result.")
    p.math("i = 1 + size(Z)         j = i + size(U)         T = atom (16j+15)",
           "output = header ++ C(Z,1) ++ C(U,i) ++ C(t,j)", size=11.7)
    p.para("In this display C(tree,start) means the list from page 34. Its variable final part puts the first numeral node at j+1+size(translation of M). Each successor layer advances by 1+size(U).")
    p.heading("Safety implies all calls terminate")
    p.para("B = λu f x.f (u x) has type C. By conversion and projection, B U takes X to X. The tree typings give Z at R, U at Y and t at T, hence also t at X. Put F₀ = t and Fᵢ₊₁ = B U Fᵢ. Every Fᵢ has type X. Thus F₂ Z has type o and reduces to F₁ (U Z), then to t (U (U Z)). Generally Fᵢ y reduces to t applied to i iterations of U on y, by induction. Safety gives strong normalization of each reduct t V(n).")
    finish(p, [("Search", [("Representative", lean("Total/Simulation","pairApply_at")), ("Rounds", lean("Total/Simulation","search_at")), ("Two inputs", lean("Total/Simulation","binary_test")), ("Translation", lean("Bracket/Transfer","preserves_application"))]),
               ("Printer", [("Equations", lean("Total/Syntax","rules")), ("Primitive recursion", lean("Total/Encode","encode")), ("Iteration", lean("Total/Calls","calls")), ("Both directions", lean("Total/Hardness","instance_iff"))])])

    p = Page(pdf, 37, "Proof K   /   the model", "Collecting infinitely many requests", links)
    p.para("Assume every t V(n) strongly normalizes. The subterms t, Z, U and all their nodes then normalize, using n = 0 and 1. Give each node atom the set of all ordinary types of its subtree, in any context, with every atom replaced by o. Call this set its requests.", lead=True)
    p.para("In the interpretation alone, give D(n) = atom 16n+14 the same kind of requests for V(n). Unused positive node positions may copy any one leaf. All these sets are inhabited by ordinary completeness. Give X all requests D(n) → o. Other atoms have no requests. No infinite meet occurs in the syntax.")
    p.heading("Open a request when an arrow is needed")
    p.para("Use the columns and candidates of page 22. Allow an outer meet projection to end at a slot, then take an arrow component of one of its requests. Call this extended choice Pick. Use Pick both for choosing the one column of components and for reading the value of a marked test. Pages 39 and 40 define the candidate and prove the laws of ⊑. A slot is an unmarked atom with requests.")
    p.para("Every type refines o since o cannot supply an arrow. A slot i refines each request A. Indeed projecting A until no outer meet remains gives an arrow or o. Only the former can contribute to an exposure. Retain that same arrow by opening i, leaving the whole chosen column unchanged.")
    p.para("For clarity, write ⊑ for preservation of membership after replacement on any finite-prefix region of rows with arbitrary entries outside, as on page 22. Reading a request works in this strong sense. In particular two disjoint regions may need different requests. Membership for the constant choices alone would lose precisely such tests.")
    p.heading("Conversely, restore one slot")
    p.math("If H ⊑ Δ → A for every request A of i, then H ⊑ Δ → i.", highlight=True, size=12.3)
    p.para("Here Δ is any finite prefix of fixed argument types and i has at least one request (page 41). Replace H throughout any region by Δ → A with A varying by finite prefix. Split into constant pieces and use the hypotheses successively, with all earlier changes in the surroundings. It remains to recover membership at Δ → i from membership for every such choice.")
    p.para("With no prefix fix a target exposure. At i it must use an arrow of a request. The chosen column has finite range. Choose one supplying request on each constant piece, preserving that column and hence all tests. Any constant choice already gives normalization. For a nonempty prefix fix the exposure, renaming and input. On the region the arrow is literal. Vary only its result as above. No outside test can cross it. Apply to that same input for each choice. Induction restores the shorter prefix in the result.")
    finish(p, [("Model", [("Requests", lean("Fan/Alphabet","demands")), ("Choices", lean("Fan/Profiles","Pick")), ("Exposure", lean("Fan/Profiles","View")), ("Candidates", lean("Fan/Rank","denote"))]),
               ("Lemma", [("Read", lean("Fan/Requests","Leq.request")), ("Restore", lean("Fan/Requests","restore")), ("Collect", lean("Fan/Requests","Leq.collect")), ("Result o", lean("Fan/Requests","Leq.top"))])])

    p = Page(pdf, 38, "Proof K   /   all typings", "Why no other term can escape", links)
    p.heading("The application rule for slots")
    p.para("Let F and A be slots for all painted ordinary typings of f and a, respectively, where painting replaces atoms by o. For every ordinary typing of f a at W we have F ⊑ A → paint(W). Induct through the last rules. At application use the requests for the two premises and arrow variance. Pairing uses distribution over the two results, projection uses covariance, and equality without equations is literal. If G is the slot for f a and this term normalizes, collect under the prefix A to get F ⊑ A → G.")
    p.para("This proves the application equations of all three trees. At S and K the two copies refine every painted typing by the instance argument of pages 23 and 24, using the schedule on page 42. Collect with empty prefix to get the leaf equations. Node assignments agree because the preorder intervals of the three trees are disjoint.")
    p.para("More explicitly, for S take any one body application with x declared at H. Use the tuple of painted types H,B,Z,H from page 24, where B is the result for g x and Z the requested result of f x (g x). For K take the two declared types. The fresh depth may depend on this introduction. If last rules combine several results, distribution under the common argument prefix combines their refinements before collecting.")
    p.heading("The three extra equations")
    p.para("Fix n. An ordinary typing exists for t V(n). Use the application rule and replace its painted result by o under ⊑, a semantic inclusion only. Thus T ⊑ D(n) → o. Collect over n to get T ⊑ X. Since Z = V(0), every request at D(0) is available at R. Collect to get R ⊑ D(0), whence X ⊑ R → o.")
    p.para("For the middle equation, put D = D(n), E = D(n+1). The two copies of composition specialize by page 42, even though D and E themselves name whole sets of requests.")
    p.math("C ⊑ (D → E) → (E → o) → D → o",
           "Y ⊑ D → E                  X ⊑ E → o", highlight=True)
    p.para("For each n collect all results at U V(n), literally V(n+1), to get the first inclusion on line two. Open X at request n+1 to get the second. By contravariance C ⊑ Y → X → D(n) → o for every n. These exhaust the requests D(n) → o of X. Collect with prefix Y,X to obtain C ⊑ Y → X → X.")
    p.heading("Close the proof")
    p.para("Each printed A ≤ B now satisfies A ⊑ B, so A and A ∩ B refine each other. The substitution lemma on pages 43–44 gives safety for all terms. Together with page 36 this proves that the printed list is safe exactly when every n has a successful k. List coding is injective, so its number belongs to Safe exactly in this case. This proves hardness and completes the theorem on page 35.")
    finish(p, [("Trees", [("Call", lean("Fan/Trees","Profile.call")), ("Application", lean("Fan/Trees","Profile.apply")), ("All nodes", lean("Fan/Trees","assign_tree")), ("Composition", lean("Fan/Closure","instance_at"))]),
               ("Conclusion", [("Start", lean("Fan/Closure","All.start")), ("Shift", lean("Fan/Closure","All.shift")), ("Finish", lean("Fan/Closure","All.finish")), ("Safety", lean("Fan/Safety","all_safe")), ("Equivalence", lean("Total/Hardness","all_iff")), ("Hardness", lean("Total/Hardness","hard"))])])

    p = Page(pdf, 39, "Proof details   /   semantics", "What a slot denotes", links)
    p.para("Let Q(m) be all painted ordinary types of m in any context. For j ≥ 1 let t(j) be the subtree at preorder index j in the three consecutive trees, using K beyond them. Give each atom i the following request set R(i), empty in every unlisted case.")
    p.math("R(16j+15) = Q(t(j))   (j ≥ 1)           R(16n+14) = Q(V(n))   (n ≥ 0)",
           "R(15) = { D(n) → o   |   n ≥ 0 }", size=11.8)
    p.para("A row is an infinite bit string. A column depends only on its first d bits for some finite d. It takes at most 2 to the power d values. This covers regions (truth values), contexts, types and all witnesses Z below.")
    p.heading("One simultaneous test")
    p.para("Part(A,B) means that B follows by zero or more outer meet projections. Pick(A,B) holds if Part(A,B), or if B is an arrow and there exist i and T with Part(A,i), T in R(i) and Part(T,B). Only one request may be opened. A slot is an atom with nonempty R. Its use in an arrow domain is unrestricted.")
    p.para("Let mark(j,b) be atom 2j+1+b. The pair is active if j modulo 8 is below 4. Active marks have no requests. Fix the schedule J(d,j) of page 42. Match(Z,r,d,j) means Z(s) = mark(j,s(d)) for every s agreeing with r on bits below d. View(F,G,H) means there exists a single column Z with the following conditions at every r. Put B = G(r) → H(r).")
    p.math("Pick(F(r), Z(r))    and either   Z(r) = B   or",
           "∃ d, active j.   Match(Z,r,d,j)   and   Pick(J(d,j), B).", size=11.9)
    p.para("Define P on columns by this recursion, identifying a type with its constant column.")
    p.math("m ∈ P(F)   ⇔   m ∈ SN   and   for every View(F,G,H),",
           "every renaming ρ and every u ∈ P(G),    (ρm) u ∈ P(H).", highlight=True, size=12.0)
    p.para("At a slot i these are precisely the tests where in each row some T in R(i) has G(r) → H(r) as a Part. Forwards, Pick at i supplies i or a requested arrow. The unmarked i fails both alternatives of View. Backwards take Z = G → H, a column since G,H are columns.")
    p.heading("Well-founded recursion")
    p.para("Level l is 0 on o, 2 on X, 3 on active marks and 1 on other atoms. Both constructors take the maximum. Height h is 0 on atoms, the maximum on meets and one plus the maximum on arrows. Let rank(F) be the lexicographic maximum of (l(F(r)), h(F(r))) over rows.")
    p.para("Projection raises neither coordinate. To expose B by a request, level drops from 1 to 0 or 2 to 1. At an active mark it drops from 3 to at most 2, even if a request is then used. Otherwise B follows by projection alone. Each child of B has no greater level and strictly smaller height than B. Thus it ranks strictly below F(r) in every case. At a row attaining the maximum for G or H this proves rank(G), rank(H) < rank(F), separately.")
    finish(p, [("Definition", [("Requests", lean("Fan/Alphabet","demands")), ("Pick", lean("Fan/Profiles","Pick")), ("View", lean("Fan/Profiles","View")), ("Candidate", lean("Fan/Rank","holds_iff"))]),
               ("Descent", [("Level", lean("Fan/Profiles","level")), ("Projection", lean("Fan/Profiles","Pick.down")), ("Row", lean("Fan/Profiles","Sight.down")), ("Column", lean("Fan/Rank","View.down")), ("Arrows", lean("Fan/Rank","holds_arr"))])])

    p = Page(pdf, 40, "Proof details   /   candidates", "The laws of the interpretation", links)
    p.heading("Closure before typing")
    p.para("A candidate lies in SN, is closed under reduction and renaming, and contains any non-abstraction whose immediate reducts all belong. In particular it contains every variable. SN itself is a candidate. Renaming preserves and reflects steps in the sense of page 25. It changes indices, never the position of an abstraction or application.")
    p.para("Induct on the rank on page 39. Intersect SN with the arrow candidate P(G) ⇒ P(H) for each View. Intersections preserve all three closure properties. An arrow requires SN and the application test on page 39. It is closed under reduction by reducing the function in each test, and under renaming by composition. For a non-abstraction f with all immediate reducts in the arrow, f normalizes. Fix ρ and induct on reductions of u ∈ P(G).")
    p.para("Every step of (ρf) u is either a function step from a reduct of f, covered by its arrow test, or an input step covered by induction and closure of P(G). No root contraction is possible. Closure of P(H) at non-abstractions gives the result. This argument uses only smaller candidates. For literal G → H the only possible View has children G,H, and it exists. Thus P(G → H) is exactly this arrow candidate.")
    p.heading("Changes in arbitrary surroundings")
    p.para("Write F[U,A] for F with A throughout region U. Change(U,A,B) means P(F[U,A]) ⊆ P(F[U,B]) for every column F. Write A ⊑ B for this at every U. Columns and regions always have finite prefix bounds. Each finite sequence of overwrites uses their maximum.")
    p.heading("Order laws")
    p.para("Projection preserves every target View with the same Z, since Pick admits earlier projections. For the converse meet law, Z(r) is an arrow or mark. At a meet its Pick therefore starts on a side. Choose left wherever it supplies Z, right elsewhere. This region depends only on the operand columns and Z. Thus membership for every finite-prefix split suffices. If A refines both sides, change A on each piece in turn. This proves the greatest lower bound.")
    p.para("Assume Change(U,A′,A) and Change(U,B,B′). To change A → B to A′ → B′ on U, take any target View with children G,H. Its selection is literal on U, forcing G,H there to equal A′,B′. Restore the old selection A → B there. This gives a source View with children G[U,A], H[U,B], since no outside Match can cross a literal arrow. Any u ∈ P(G) belongs to P(G[U,A]) by the first change. Apply the source test with u and the given renaming. The second change transfers its result from P(H[U,B]) to P(H).")
    p.para("For (A → B) ∩ (A → C) ⊑ A → (B ∩ C), fix a target test. For each split of U choose the corresponding literal arrows in the source meet, retaining the same outside selection and domain. Apply with the same input. Every result split is thus available, giving the meet by the previous law.")
    finish(p, [("Changes", [("Regions", lean("Fan/Shift","Shift")), ("Choice", lean("Fan/Shift","split_meet")), ("Arrow", lean("Fan/Shift","Shift.arrow")), ("Distribution", lean("Fan/Order","Leq.dist"))]),
               ("Closure", [("Candidate", lean("Candidates","Candidate")), ("Arrow", lean("Candidates","arrow")), ("Renaming", lean("Candidates","strong_rename")), ("Literal", lean("Fan/Rank","holds_arr"))])])

    p = Page(pdf, 41, "Proof details   /   restoration", "Why a finite selection suffices", links)
    p.para("Fix i with R(i) nonempty. Write ΔW for A(1) → … → A(k) → W with a fixed finite list Δ of types, pointwise when W is a column. Allow k = 0. Fix any region U. Write W ∈ S(U) when W is a column with W(r) ∈ R(i) at every r in U. Outside U it is unrestricted.")
    p.heading("Restoration lemma")
    p.para("For every column F, term m, region U and prefix Δ the following implication holds.")
    p.math("(∀ W ∈ S(U),   m ∈ P(F[U, ΔW]))   ⇒   m ∈ P(F[U, Δi]).", highlight=True, size=12.0)
    p.para("Induct on Δ with F,m arbitrary. A constant request gives SN in either case. Take any target View with witness Z and children G,H. For empty Δ the selected Z(r) on U must be an arrow supplied by a request, by page 39. For each distinct value of Z on U choose one supplying request. Set W(r) to that supplier on U and to one fixed request elsewhere. The larger of the bounds for U and Z bounds W. On U we now have Part(W(r),Z(r)). Elsewhere nothing changed. The very same Z therefore witnesses the same G,H for this choice of W. Its test follows from the premise.")
    p.para("For Δ = A,Δ′ the selection on U is the literal A → Δ′i. Thus G = A and H = Δ′i there. Fix a renaming ρ and u ∈ P(G). For each W ∈ S(U) put")
    p.math("Z′ = Z[U, A → Δ′W]              H′ = H[U, Δ′W].", size=12.2)
    p.para("Then Z′ witnesses View(F[U, ΔW],G,H′). On U this is literal. Outside U a Match cannot have met U, since it would have required a mark at a literal arrow. Hence the premise gives (ρm) u ∈ P(H[U, Δ′W]) for every W. Apply induction with surrounding column H and term (ρm) u. It gives membership in P(H[U, Δ′i]) = P(H). This proves the test.")
    p.heading("Collecting constant refinements into a slot")
    p.para("Suppose B ⊑ ΔT for every T ∈ R(i). Fix F,U and m ∈ P(F[U,B]). Fix any W ∈ S(U). List its distinct values T(1),…,T(s) on U. Let U(j) consist of rows in U with W(r) = T(j). Each is a region. Start at F(0) = F[U,B] and put F(j) = F(j−1)[U(j), ΔT(j)].")
    p.para("Disjointness gives F(j−1) = F(j−1)[U(j),B]. Use B ⊑ ΔT(j) on U(j) with surroundings F(j−1). Thus m ∈ P(F(j)) successively. The last column is F[U, ΔW], also for empty U. Since W was arbitrary the lemma gives m ∈ P(F[U, Δi]). Varying F,U,m proves B ⊑ Δi.")
    p.heading("Example with two different choices")
    p.para("Take i = X and Δ = Y,X. Split U by the first bit. Suppose W uses D(0) → o on bit 0 and D(2) → o on bit 1. First change B to Y → X → D(0) → o on bit 0. The bit 1 part still carries B. Use the second hypothesis there with the entire first part already changed. In the lemma, the same two arguments are tested for both choices before the final X is restored. Page 42 supplies these hypotheses for B = C at every index.")
    finish(p, [("Restore", [("Requests", lean("Fan/Requests","asked_arrow")), ("Outside", lean("Fan/Shift","Sight.outside")), ("Induction", lean("Fan/Requests","restore"))]),
               ("Collect", [("Pieces", lean("Cube/Rows","assemble")), ("Joining", lean("Fan/Shift","Shift.join")), ("Collection", lean("Fan/Requests","Leq.collect")), ("Trees", lean("Fan/Trees","Profile.gather"))])])

    p = Page(pdf, 42, "Proof details   /   composition", "The six parameter letters", links)
    p.para("Given any four types below level 3 with codes a,b,c,e and any prefix bound k, put v = L(a,L(b,L(c,e))) and d = L(v,k). Then d > k. At any depth read its first projection as v and unpack these four entries. Decode an invalid or level 3 entry as o. Assign the results to pairs 8j through 8j+3 in every group j. At our d the projection laws of page 34 recover exactly the four prescribed types. Thus a single schedule J works beyond every bound.")
    p.heading("Transport through a whole cylinder")
    p.para("Let U fix the first d bits. For active j write a*(r) = mark(j,r(d)) and A = J(d,j). We prove Change(U,a*,A). In a target View over A the selection on U cannot be an active mark by level. Thus each selected value there is the literal arrow B = G(r) → H(r), with Pick(A,B). Replace this selection on U by a*, obtaining Z′.")
    p.para("Now Pick(a*(r),Z′(r)) holds by zero projections. Match(Z′,r,d,j) holds on the entire cylinder. The other Pick in View is Pick(J(d,j),B), exactly the original Pick(A,B). No request of a mark is used. Outside matches avoid U since U held only literal arrows. Thus the same children G,H are tested at the source, proving the change.")
    p.para("Conversely, over a* only the mark itself can be selected. Any test whose cylinder meets U must have depth d. Otherwise flip the later of the two bits in a common row. This preserves both prefixes but contradicts equality of the prescribed bits. At equal depth the cylinder must be U itself and its pair is forced. Replace the marks there by the requested literal arrows from A. This proves the converse. The same bit argument forces one pair on U even for a* ∩ b*. Thus A ∩ B may be changed to that meet of marks, as needed for S.")
    p.heading("Composition at every requested output")
    p.para("For D = D(n), E = D(n+1), choose a depth scheduling D,E,o,o beyond the region being changed. Split that region into whole cylinders at this depth. On each, project the printed meet according to the free bit. The two parameter triples use the following atoms.")
    p.math("bit 0     (1,3,5)                 bit 1     (2,4,6)",
           "(a*,b*,c*)   ↔   (D,E,o)    on the whole cylinder", highlight=True)
    p.para("To change the selected type to (D → E) → (E → o) → D → o, change D → E to a* → b* and E → o to b* → c* in the two contravariant inputs. In the result change a* → c* to D → o. Each uses the two transfers above and page 40, with arbitrary surroundings. Join the cylinders. This proves precisely the specialization used on page 38.")
    p.heading("Closing the shift")
    p.para("Let Y be the successor slot. Page 43 proves Y ⊑ D → E by collecting its painted results. X refines E → o by opening its request at n+1. Thus change the first input to Y and the second to X. The result D → o is the nth request of X. Apply page 41 under the prefix Y,X. This holds for each proposed exposure of the final result, even if its different rows read different numeral requests.")
    finish(p, [("Pairs", [("Schedule", lean("Fan/Schedule","plentiful")), ("Read", lean("Fan/Marks","read_job")), ("Give", lean("Fan/Marks","give_job")), ("Two pairs", lean("Fan/Marks","give_two"))]),
               ("Use", [("Specialize", lean("Fan/Marks","specialize_pair")), ("Composition", lean("Fan/Closure","instance_at")), ("S", lean("Fan/Schedule","leaf_s")), ("K", lean("Fan/Schedule","leaf_k"))])])

    p = Page(pdf, 43, "Proof details   /   all terms", "Restoring the typing rules", links)
    p.heading("Ordinary applications in the three inclusions")
    p.para("Write Q for painted ordinary types as on page 39. Suppose slots F,A request Q(f), Q(a). For each W in Q(f a) prove F ⊑ A → W by induction on the ordinary typing. An application with painted domain B gives F ⊑ B → W and A ⊑ B by reading requests. Use contravariance. Pairing combines the two results by distribution on page 40. Projection uses covariance and ordinary equality is literal. No other rule can end such a typing.")
    p.para("For each n choose W in Q(t V(n)) by ordinary completeness. Thus T ⊑ D(n) → W ⊑ D(n) → o since o supplies no arrow. Collect over n with empty prefix for T ⊑ X. For every W in Q(V(n+1)), literally Q(U V(n)), we have Y ⊑ D(n) → W. Collect with prefix D(n) for Y ⊑ D(n) → D(n+1). Page 42 now applies for every n. Finally R reads every request of D(0), so collection gives R ⊑ D(0). The zeroth request of X gives X ⊑ R → o.")
    p.heading("A separate lemma for the final rules of D")
    p.para("Assume the sides of each equation refine each other. This extends to congruence by induction, using both directions at arrow inputs, the meet law, composition and symmetry. Fix a term v. For each row r let S(r) be a set of possible syntax results. Say T can be restored on U if for every surrounding column F,")
    p.math("(∀ columns W with W(r) ∈ S(r) on U,   v ∈ P(F[U,W]))   ⇒   v ∈ P(F[U,T]).", size=11.35)
    p.para("Suppose disjoint regions U,V have restorable targets A,B. To restore A on U and B on V simultaneously, assume the premise on their union. For arbitrary allowed choices W on U and Z on V this gives")
    p.math("v ∈ P(F[U,W][V,Z]) = P(F[V,Z][U,W]).", size=11.7)
    p.para("Fix Z and use restoration on U with surroundings F[V,Z]. This gives membership in P(F[U,A][V,Z]) for every Z. Restore on V with surroundings F[U,A] to get membership in P(F[U,A][V,B]). Overwrites combine choices because taking a maximum preserves finite bounds. Induct to join any finite partition.")
    p.para("On a piece with constant S, suppose a type follows from S by pairing, projection and conversion. It can be restored on every subregion. Induct on this derivation. For a seed take W equal to it. After projection or conversion restore the premise and use its refinement on that region. For pairing, split the region arbitrarily. Restore the first child on one part and the other on the rest. Apply the join just proved to the two child targets. All such splits imply the meet by page 40. In particular the two subderivations never have to make the same choice on a given row.")
    finish(p, [("Profiles", [("Read", lean("Fan/Requests","Leq.request")), ("Application", lean("Fan/Trees","Profile.call")), ("Gather", lean("Fan/Trees","Profile.gather")), ("Top", lean("Fan/Requests","Leq.top"))]),
               ("Rules", [("Equality", lean("Fan/Sound","Models.equal")), ("Join", lean("Cube/Lift","Force.join")), ("Pair", lean("Fan/Sound","pair_at")), ("Cast", lean("Fan/Sound","cast_at")), ("Induction", lean("Fan/Sound","restore_rules"))])])

    p = Page(pdf, 44, "Proof details   /   all terms", "Substitution for every open typing", links)
    p.para("Assume the equations are valid as on page 43. For arbitrary columns Γ,T of contexts and types, a term m and a simultaneous substitution σ, we prove")
    p.math("∀ r, Γ(r) ⊢ m : T(r)    and    ∀ i, σ(i) ∈ P(Γ(−)(i))    imply    mσ ∈ P(T).", highlight=True, size=11.6)
    p.para("Induct on m with all other data arbitrary. Let S(r) be all results obtainable by a last lookup, application or abstraction for this m in Γ(r), allowing full typings as premises. Each T(r) follows from these by the three final rules on page 43. Split into constant (Γ,T) pieces. Each has constant S. Apply page 43 to v = mσ on each piece and join. It thus suffices to prove membership for every column W with W(r) ∈ S(r) everywhere.")
    p.heading("The three syntax cases")
    p.para("Lookup gives W(r) = Γ(r)(i), so use the hypothesis on σ. For an application choose one witnessing domain per distinct value of (Γ,W). This gives a column A and typings of the function at A → W and argument at A in each row. Apply both inductions, then use the literal arrow with identity renaming.")
    p.para("For λb choose domain and result the same way, giving W = A → B and a typing of b at B under Γ extended by A in each row. Fix any renaming ρ and u ∈ P(A). Put τ(0) = u and τ(i+1) = ρ(σ(i)). Renaming closure on page 40 gives the substitution hypothesis for all old indices. Body induction yields bτ ∈ P(B).")
    p.para("First take ρ(i) = i+1 and u the variable 0, which belongs to every candidate. Then bτ is the body of (λb)σ, so that body and the abstraction normalize. For arbitrary ρ,u let c be the body of ρ((λb)σ). It normalizes by renaming. Its contraction c[u] equals bτ by substitution composition, since index 0 becomes u and each old index i+1 becomes ρ(σ(i)).")
    p.heading("Restoring the root redex")
    p.para("For any candidate P, if c,u normalize and c[u] ∈ P then (λc) u ∈ P. Induct on reductions of c and inside that on reductions of u. The root reduct is given. A body step induces a step after substitution. An input step induces a finite sequence reducing all copies, possibly none. Both facts follow by structural induction with lifting under binders. Closure gives membership of the new contractum, then induction gives membership of the corresponding reduct. The application is a non-abstraction, so page 40 applies.")
    p.para("Use P = P(B). This proves every arrow test. Constant columns and identity substitution now give SN for every typing, including open terms and discarded arguments.")
    p.heading("A discarded argument still matters")
    p.para("If b always returns zero, every numeral call normalizes. This proof excludes both Ω = δ δ and (λx.I) Ω at every type under the corresponding equations. The latter can return I but can also contract inside Ω forever. The input normalization hypothesis is essential even when no copy survives.")
    finish(p, [("Syntax", [("Restore", lean("Fan/Sound","lift_final")), ("Environment", lean("Fan/Sound","Matches.extend_env")), ("Induction", lean("Fan/Sound","fundamental")), ("Safety", lean("Fan/Sound","Models.safe"))]),
               ("Binder", [("Extend", lean("Candidates","extend")), ("Composition", lean("Candidates","subst_subst")), ("Steps", lean("Candidates","subst_step")), ("Abstraction", lean("Candidates","abstraction"))])])

    p = Page(pdf, 45, "Proof details   /   arithmetic", "A numerical test for both proofs", links)
    p.para("Use L for pairs and list cons, 0 for nil. Let V(e,c,w) check a proof of claim c under list code e, returning 0 on success. Write List(e) for the syntax claim, Sub(m) for existence of a typing of subject code m. Decode n as (m,d), k as (s,h) by the total projections on page 34. The test for page 35 is")
    p.math("V(0, List(e), s) = 0     and     ( V(e, Sub(m), d) = 0  ⇒  V(0, Sub(m), h) = 0 ).", highlight=True, size=11.4)
    p.para("For every n some k must pass. At n = 0 this already forces a valid list. Pairing any subject with any proof as n then gives the inclusion on page 35. Conversely for each n pair a syntax proof with the required ordinary proof, using 0 if the antecedent fails. This handles even numbers outside the range of L.")
    p.heading("Finite proofs on numbers")
    p.para("Claim 0 is always true. A command gives one conclusion and two premises, padding with 0. Start a stack at [c]. Decode w as fuel and command stream. A tick pops a zero goal without reading a command. Otherwise the next instruction gives a command and two proposed premises. Check that the command yields exactly the stack head with those premises. Replace the top by the two premises, second first. The state pairs stack and unread stream. Zero denotes permanent failure. An empty stack stays empty. Accept after the given ticks exactly on success with empty stack. Indexed reads iterate rest. All operations are primitive recursive.")
    p.para("Working backwards, provability of the remaining goals gives provability of the earlier ones, even for noncanonical streams. Conversely visit each nonzero conclusion before the second and then first subtree. Induction gives a stream and tick count clearing this goal over any remaining stack. A zero goal takes one tick and no instruction.")
    p.heading("What the commands mean")
    p.para("Use distinct claim tags 1 to 6 for type, pair, list, equality, typing and subject. Term tags 0,1,2 carry a variable index, body or pair of children. Cases 0–5 build types, pairs and lists by constructors. Cases 6–11 give a listed equation by position, reflexivity, symmetry, transitivity and the two congruences. A missing position gives reflexivity at the default type. Cases 12–18 are lookup, λ, application, pairing, two projections and conversion. Case 19 forgets context and type. Other commands give only 0.")
    p.para("Decode auxiliary type numbers as arrows or meets on exact constructor codes, otherwise as atoms indexed by rest. Each child is smaller. Contexts read these types by index. Thus pushing commutes with decoding. Induction recovers the indicated judgments on valid lists. Subject codes are built exactly, using disjoint tags, so pairing and the two proofs agree on the term. Conversely encode every proof using the context prefix covering the free indices. Under λ prepend its domain. This proves the displayed test exact. Input 1 fails even though the empty list 0 passes.")
    finish(p, [("Machine", [("Reader", lean("Numerical/Horn","check")), ("Recursion", lean("Numerical/Horn","check_prim")), ("Exactness", lean("Numerical/Horn","exact_check")), ("Commands", lean("Numerical/Rules","rule"))]),
               ("Proofs", [("Print", lean("Numerical/Print","print_subject")), ("Read", lean("Numerical/Read","subject_iff")), ("Comparison", lean("Numerical/Upper","inclusion_iff")), ("Bound", lean("Numerical/Upper","upper")), ("Controls", lean("Numerical/Controls","examples"))])])

    pdf.save()
    return stream.getvalue(), links


def check_pdf(data, links):
    reader = PdfReader(BytesIO(data), strict=True)
    if len(reader.pages) != PAGES:
        raise ValueError(f"Expected {PAGES} pages")
    actual = []
    keys = [TITLE, "each increment", "its own code", "failures can we",
            "readings of one trace", "substitution can reveal", "symbolic terms count", "shared trace", "One call", "type tables", "extra arrow", "each letter", "An unsafe theory", "Typing and the head", "another term cannot", "finite test for growing", "path can hide", "loop in a discarded", "tests cover every", "same tests fail", "tree as a list", "term in every row", "two copies serve", "one typing to safety", "replacements compose", "restore the last rules", "cannot all be recognized", "lambda terms to finite", "choices make a run", "Church iteration", "recursive call", "outside tests survive", "premises for substitution", "header and the search", "exact complexity", "every input", "infinitely many requests", "no other term", "a slot denotes", "laws of the interpretation", "finite selection suffices", "six parameter letters", "Restoring the typing rules", "every open typing", "test for both proofs"]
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
