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
REV = "7db990e9e16bda7034dd203bf70f7dd2301f09ef"
LOCAL = f"https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/{REV}/"
TLCA = "https://tlca.di.unito.it/opltlca/problem11.pdf"
DAVID = "https://arxiv.org/pdf/0905.1032#page=13"
DR = "https://github.com/mrhaandi/lambda-cap/blob/3b08f0d5d693355b967d26f7560890da030458c8/MainResult.v#L19-L51"
SSTS = "https://github.com/uds-psl/coq-library-undecidability/blob/11c41e0637f0c5219ad1c4c92d11609b7e072c31/theories/StringRewriting/"
ORDINARY = "https://arxiv.org/pdf/2503.09831#page=18"
COMPUTATION = "https://www.enseignement.polytechnique.fr/informatique/INF412/uploads/Main/polyinf412english-goodINF412ENGLISH.pdf#page=125"
FONT_URL = "https://github.com/dejavu-fonts/dejavu-fonts/releases/download/version_2_37/dejavu-fonts-ttf-2.37.zip"
FONT_HASH = "7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a"
W, H = A4
L, R = 49, W - 49
INK, SEA, GREY, FAINT, TINT = map(HexColor, ["#172943", "#006960", "#40576A", "#BFCFD3", "#EEF6F4"])
TITLE = "Safety of equations on intersection types"
PAGES = 10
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
    p.para("Even for one equation T = T ∩ U, no algorithm recognizes exactly the safe inputs. It cannot always say yes on safe equations and avoid saying yes on unsafe ones, even with unlimited time on the latter.", lead=True)
    p.heading("What TLCA problem 11 asks")
    p.para("Which equations preserve strong normalization? We call a finite set E safe if every term typable in any finite context at any type admits only finite β-reductions. Steps are allowed under abstractions and in both children of an application. The source asks for a condition. Page 8 gives one. The theorem above answers the separate algorithmic question.")
    p.para("We use Curry-style system D on pure, possibly open lambda terms. Types are trees of atoms, arrows and binary intersections. Use lookup, arrow introduction and elimination, intersection introduction on the same term and both projections. Conversion changes the result type by the least congruence containing E. Atoms are fixed. We add no substitution instances, universal type or subtyping. Lists represent sets by membership.")
    p.heading("One equation in action")
    p.para("Write I = λx.x and δ = λx.x x. Take distinct atoms A, L, n. Arrows associate to the right. A single test asks for A after adding a marker of type L. A slot e already supplies A, so the closed term λe y.e passes the test.")
    p.math("N = n ∩ (n → n)       H = N → n       Y = (H → H) ∩ (N → N)",
           "T = A → L → A                    U = H → Y → N", highlight=True)
    p.para("The term has type T. Convert to T ∩ U and project U. Now supply δ at H and I at Y. The result V has type N and reduces to δ. Project n → n and n from the two copies of V. Thus V V has type n and reduces to δ δ, which contracts to itself.")
    p.heading("Why this scales")
    p.para("For a register program P on input x we build a finite table. All its tests must accept the same instruction sequence. T checks the sequence and U runs it as above. The crucial converse rules out every unintended divergent typing, including those using free variables. Pages 5 and 6 prove this for any covered table.")
    p.math("P accepts x    ⇔    the table succeeds    ⇔    { T = T ∩ U } is unsafe.", highlight=True, size=12.1)
    p.para("Feed this compiler to a proposed recognizer and run the resulting program on its own code. Pages 2 and 3 give the contradiction. Page 4 locates the exact complexity of the covered inputs. Pages 7 to 10 give the characterization, examples and a second reduction.")
    finish(p, [("Source", [("Original question", TLCA), ("Assignment", core("Rules","Has")), ("Equality", core("Rules","Equal")), ("Finite contexts", core("Rules","finite_iff"))]),
               ("Lean", [("Table lemma", lean("Extract/Equivalence","safe_iff_no_program")), ("Register reduction", lean("Counter/Equivalence","safe_iff")), ("No recognizer", lean("Counter/Diagonal","no_singleton_recognizer"))])])

    p = Page(pdf, 2, "The reduction", "One marker for each increment", links)
    p.para("A finite program has edges (p, operation, register, q). At location p take any enabled edge to q. Increment always works. Decrement requires a positive value. A zero test succeeds only at zero and leaves it unchanged. Start at 1 with x in register 0 and zero elsewhere. Acceptance means some finite path reaches 0. First double all old locations. Load x by a chain of x increments from empty registers into location 2. From odd location 2i+1 increment to the preceding odd location, using 2 as the exit from 1. Start at 2x−1 for x positive, otherwise at 2.")
    p.heading("The table language")
    p.para("A table lists slots and a nonempty bundle of demands. Each demand (r,A) pushes a marker of role r at index zero, shifting older indices up one, and asks for label A. A trace is a list of Grow or Move instructions followed by Stop. Each names a slot index. All demands use exactly the same trace, but each may choose a different row in the named slot.")
    p.para("At A, Stop accepts a listed A. Grow chooses a row (bundle,A) and checks the rest on every demand of the bundle. Move also names a marker index j. Choose a row (r,B,A), require role r at j and check the rest at B without a push. Slot rows are nonempty. Coverage means a fixed marker slot exists for every role used by Move.")
    p.heading("The simulation")
    p.para("Use fixed markers 0, 1, 2. Start with two demands of role 0, one for the starting control label and one for a guard. There is one slot per edge. Require the edge’s source control label and change it to its target. The guard persists. Use disjoint labels for control locations, guard, spent units and live units of each mentioned register. Each increment adds one demand for a unit. At any point the value of r counts its live units.")
    p.para("Increment r uses Grow. Push role 1 on control. Split the guard into guard with role 0 and a new live r with role 2. On all old units keep the label and push role 0. Hence each new column has a unique 2, in its own unit. Future units inherit all old columns from the guard.")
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
    p.para("Only finitely many registers are touched. Read input at 0 and all other parameters at 1. Return at 2. Shift the continuation beyond the block, keeping location 0. Read its first register at 2 and the rest above all scratch space. Projection commutes with every update, so both directions hold even for branching continuations.")
    finish(p, [("Coding", [("Pair", lean("Counter/Arithmetic","root_link")), ("Fold", lean("Counter/ListCode","fold_left")), ("Print", lean("Counter/Compile","compile")), ("Diagonal input", lean("Counter/Compile","diagonal"))]),
               ("Lean", [("Blocks", lean("Counter/Blocks","Real")), ("Iteration", lean("Counter/BlocksExpr","body_run")), ("Precompose", lean("Counter/BlocksExit","precompose")), ("Contradiction", lean("Counter/Diagonal","impossible"))])])

    p = Page(pdf, 4, "Complexity", "Which failures can we recognize?", links)
    p.heading("Why registers suffice")
    p.para("Recognizable means that a program accepts exactly the members. It may run forever elsewhere. Register acceptance has this usual meaning. Enumerate finite runs to simulate it. Conversely, store the two sides of a Turing tape as stacks with nonzero digits in a fixed base. Keep the current symbol in finite control. Push by multiplication and addition, pop by division with remainder, and read blank at empty. A spare register and finite control implement each by repeated unit transfers. Load unary input by decrementing the input register. This standard equivalence and the hierarchy terminology below are ordinary mathematics.")
    p.heading("A decidable family with an exact bound")
    p.para("Let C consist of literal singleton lists printed from covered tables. Recover the number of slots from U. The last arrow ends in the meet N. All earlier ones end in arrows. Its successive domains Y, H, K or W identify the slot kinds. Read the corresponding domains of T. A bundle is printed as its tail nested to the right, ending with its head. No individual row has a meet at the root. Strip the meets, recover the rows and invert the role and label indices. Induction recovers every table exactly. On malformed inputs use defaults. Reprint and compare both types in full, then check finite coverage.")
    p.math("E ∈ C and safe   ⇔   for every trace c, E ∈ C and c fails on its table.", highlight=True, size=11.9)
    p.para("A trace is finite syntax. Check it recursively, scanning finite rows and keeping the same suffix for every child. Enumerate all traces by length and index bound together. Thus the safe members of C form a Π⁰₁ set, meaning the complement is recognizable. Every recognizable language has a register program P. The computable map x ↦ E(P,x) always lands in C and reduces its complement to this set. Hence the set is Π⁰₁-complete. For members of C, unsafety even has a typed witness reducing to δ δ.")
    p.heading("Arbitrary finite inputs")
    p.para("Take a packet containing a finite context, term, proposed type and proof tree. Check context width and each typing rule against E, including a finite congruence tree for each conversion. Induction gives soundness and a packet for every typing. Define R(E,p,k) to accept an invalid packet or the absence of a reduction path of length k from its term.")
    p.para("List each root contraction and every lifted child step, including under λ. This is finite by structural recursion. The absence test is false at zero and at k+1 requires absence at k on every successor. A bound implies strong normalization by induction. Conversely induction on strong normalization gives a bound one above the maximum for the finite successor list, using zero for the empty maximum.")
    p.para("Thus safety is ∀p ∃k R(E,p,k), a Π⁰₂ upper bound. Finite trees have effective constructor codes. No shared cutoff is assumed. Whether every unsafe E has a finite cycle witness, or even a recognizable failure test, remains open here.")
    finish(p, [("Syntax", [("Inverse", lean("Degree/Inverse","roundtrip")), ("Class", lean("Degree/Check","image")), ("Test", lean("Degree/Boundary","universal")), ("Hardness", lean("Degree/Boundary","hard")), ("Cycle", lean("Period/TraceCycle","covered_unsafe_cycle_iff"))]),
               ("Scope", [("Packets", core("Effective","finite_test_iff")), ("Paths", core("Depth","strong_iff")), ("Bournez, Thm 8.9", COMPUTATION), ("Register codes", lean("Counter/Compile","fixed"))])])

    p = Page(pdf, 5, "Proof A   /   covered tables", "What can a free variable fake?", links)
    p.para("Build T as an arrow chain, last slot outermost. Use distinct fresh atoms for "
           "role i and label i, numbered 2i+1 and 2i+2. Take n to be atom 0. A bundle of demands means the intersection of r → A "
           "over its entries. The final result is the initial bundle. Intersect the "
           "rows x₀,…,xₖ as x₁ ∩ (… ∩ (xₖ ∩ x₀)…), or x₀ alone. Stop contributes A, Move contributes r → B → A, and "
           "Grow contributes its child bundle → A. A fixed marker has its role.")
    p.para("Use the same slots in U, replacing a fixed marker by Y, Stop by H, "
           "Grow by K and Move by W. The result is Y → N. Take N, H, Y from page 1 and put")
    p.math("K = ((Y → H) → H) ∩ ((Y → N) → N)",
           "W = (Y → H → H) ∩ (((H → N) → H → N) ∩ (Y → N → N))")
    p.para("Abstract the slots and initial marker. Use e for Stop, g (λy.child) "
           "for Grow and t y child for Move. Induction on a successful trace types "
           "it at T by projection and pairing on identical syntax. Convert as on page 1. "
           "Supply I, δ, λf.f I and λm v.m v respectively, then I. Each has its U "
           "input type by the displayed arrows. Each marker becomes I, so induction "
           "reduces the result to δ and page 1 gives a loop.")
    p.para("For Grow the supplied function has type (Y → H) → H by applying its input to I at Y. The same argument gives the second conjunct of K. For Move the supplied term applies its first input to its second. Project H → H or N → N from Y in the outer two cases. The middle case uses H → N directly.")
    p.heading("Real terms and symbolic terms")
    p.para("Call a real term inert if ordinary D can give it every type, choosing "
           "the context separately. Interpret n by these terms, intersections by "
           "intersection and arrows by mapping every input into the output set. "
           "Variables are inert. An inert head applied to a strongly normalizing "
           "argument stays inert by ordinary completeness and merging contexts. "
           "Thus every type here contains inert terms and implies strong normalization "
           "by induction, testing arrows on a variable. N means exactly inert.")
    p.para("For the application fact, type the argument at some A by ordinary "
           "completeness. For any goal B, type the head at A → B. Intersect the "
           "two declarations of each variable and use projection to recover both.")
    p.para("For symbolic terms a world labels each free index by an ordinary variable "
           "name or a slot. A realization substitutes that variable or any real member "
           "of that slot’s real type. Call a term robust if all realizations strongly "
           "normalize. Interpret n by inertness under every realization. At arrows "
           "test after every label-preserving renaming into any world, on every "
           "symbolic input there. Intersections again use both tests.")
    p.para("On types built from n this equals testing all realizations. Induct on "
           "types. In the forward arrow case keep the old world on even indices and "
           "put ordinary names on odd indices. Copy any real argument onto the odd indices. "
           "Every realization restores it unchanged. Conversely pull the realization back along the renaming.")
    finish(p, [("Lean", [("Slot types", lean("Trace/Tables","symbolic")), ("Program typing", lean("Trace/Compile","program_typed")),
                        ("Reduction", lean("Trace/Run","accepted_unsafe"))]),
               ("Model", [("Inert terms", lean("Marker/Real","Inert")), ("Arrows", lean("Marker/World","point_arrow")),
                          ("Transfer", lean("Marker/Transfer","transfer"))])])

    p = Page(pdf, 6, "Proof A   /   converse", "Recover one shared trace", links)
    p.para("Give roles and labels finite proof trees. Both admit an ordinary variable "
           "head with robust arguments. A role also admits a bare matching marker. "
           "A label also admits the Stop, Grow and Move rules on page 2 with "
           "operator heads from the table. For Grow test the function on a fresh "
           "marker under each demanded role. For Move the marker argument must "
           "have the row’s role. Both trees also allow undoing a head beta step "
           "whose argument is robust, anywhere on the function spine.")
    p.para("All role trees realize into Y and label trees into H. Induct on trees. "
           "For Grow vary the fresh marker’s realization over all Y in one demand. "
           "The first K arrow applies. For Move use the first W arrow. Undoing a "
           "head step preserves inertness by ordinary head expansion with a typed "
           "argument. This lifts to arrows by retaining the trailing inputs.")
    p.para("These interpretations contain ordinary variable spines with robust "
           "arguments, are robust, respect renaming and allow that head expansion. "
           "All four facts lift through arrows and meets. For robustness at an arrow "
           "apply to a fresh ordinary variable. Thus substitution respects typing "
           "if the equation holds. At abstraction test an arbitrary input after "
           "renaming, use the body induction, then expand the head step. At conversion "
           "use compositionality. Ordinary variables then give safety for open terms.")
    p.para("To see the synchronization point, induct on one tree with the other tests arbitrary. Require the same syntax, realization and index map. A head step cannot coexist with a bare token or a variable spine. A root contraction and a step in its left child are disjoint. Induction down the spine gives a unique target. This holds before realization, which might introduce new redexes.")
    p.heading("Suppose T fails to imply U")
    p.para("Choose a realization and real inputs giving a non-inert result. Apply "
           "the T term to fresh slot indices realized by those inputs. These satisfy "
           "their symbolic types by the tree rules. For every initial demand use the "
           "same new index and real marker, varying its role. This gives label trees "
           "for identical syntax and a common non-inert realization.")
    p.para("Induct on the first tree. An ordinary head is impossible. A head step "
           "is unique and common to all trees. Its realization remains a step, and "
           "inertness afterwards would imply inertness before. Otherwise the same "
           "operator index occurs in every row. Stop finishes. For Grow the second K "
           "arrow forces some Y input giving a non-inert child. Push that value "
           "in every demand and recurse on the first child.")
    p.para("For Move the last two W arrows force both marker and child non-inert. "
           "By unique head steps the marker reaches the same bare index in all "
           "rows. Recurse on the child. Map old operator and used marker indices to fixed "
           "slots of their labels, possible by coverage, and new ones to their binders. "
           "This extracts one trace. Without one, T implies U, validating T = T ∩ U.")
    p.para("Coverage matters even for markers already in the world. Assign one "
           "fixed slot per usable old label. New markers are tracked by position, "
           "so their roles can vary from cell to cell without changing the trace.")
    finish(p, [("Lean", [("Trees", lean("Probe/Trees","Cell")), ("Probes", lean("Probe/Slots","slot_typed")),
                         ("Substitution", lean("Marker/Sound","Valid.fundamental")), ("Safety", lean("Marker/Sound","Valid.safe"))]),
               ("Proof", [("Common marker", lean("Extract/Invert","shared_role")),
                          ("Extraction", lean("Extract/Program","extract")),
                          ("Goal", lean("Extract/Equivalence","demand_test")),
                          ("Safe control", lean("Extract/Equivalence","split_safe"))])])

    p = Page(pdf, 7, "Proof B   /   sharp witness", "One call captures every failure", links)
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
           "This needs no typing or closedness. Take M = δ δ under o = o → o to attain three.")
    p.heading("Divergence without a cycle in any reduct")
    p.para("Put D(a,b,c) = a ∩ ((a → b) ∩ (b → c)). Let P = D(a,b,c), Q = D(d,e,f) and E = {P = Q → f}. Then J = λx.x(x x) has both P → c and Q → f by projection, hence P by conversion. Thus J J has c. J J → J (J J) repeats inside. All reducts are trees of applications of J. Every step replaces J S by S (S S) and strictly increases size since S contains at least one J. No cycle is reachable. This leaves open a different witness for E.")
    p.finish([("Lean", [("Close M", core("Guard","close_term")), ("Normality", core("Guard","guard_normal")),
                         ("Typing", core("Guard","guarded")), ("Recover U", core("Guard","single_reduces"))]),
              ("Checks", [("Build F", core("Guard","make_probe")), ("Exact length", core("","sharp_probe")),
                         ("Two steps", core("Optimal","two_steps_force_strong")), ("Growth", lean("Period/Growing","growM_no_reachable_cycle"))])])

    p = Page(pdf, 8, "Proof B   /   characterization", "What the type tables must agree on", links)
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
           "Page 7 constructs such an F satisfying the premise for every original typing.")
    p.para("For example, pairing an arbitrary left tree with an unrelated right one would fail even for E empty. On the left take λz.I. On the right take λz.z δ δ. It is normal, yet applying it to I reaches δ δ, so it cannot have the required ordinary match.")
    p.heading("The cost of a single match")
    p.para("Fix E = {o = o → o}. Induction types every M at o, so page 7 gives "
           "the premise. A match implies M strongly normalizes. If it does, type M "
           "in ordinary D and repeat page 7 to get the same F and hence a match. "
           "This encodes strong normalization in one tree for a fixed unsafe E. The decision proof on pages 1 to 3 varies E.")
    p.finish([("Lean", [("Operations", lean("Tables","table_app")), ("Same F", lean("Basis","Basis.realize")),
                         ("Match", lean("Basis","accepts_iff")), ("Criterion", lean("Identity","tlca11")),
                         ("Example", lean("Witness","worked_table"))]),
              ("Details", [("Ordinary D", lean("Complete","ordinary_iff")), ("Barenbaum et al., Cor. 4.1", ORDINARY),
                           ("One match", lean("Scope","individual_test")), ("Exact transfer", lean("Scope","probe_strong_iff"))])])

    p = Page(pdf, 9, "Proof C   /   examples", "Why the extra arrow is harmless", links)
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

    p = Page(pdf, 10, "Proof D   /   alternate reduction", "A row for each letter", links)
    p.para("SSTS01 asks whether some nonempty word of zeros can become all ones. "
           "A finite list gives rules ab → cd on natural numbers. Apply a rule to "
           "any adjacent pair. For example, 00 → 12 and 20 → 11 give 000 → 120 → 111.")
    p.para("Here is the earlier proof via SSTS01. It uses the external undecidability theorem linked below. The register proof on pages 1 to 6 is independent of it. We adapt the parallel tests of Dudenhefner and Rehof to the trace language of page 2. Include fixed markers of all three roles. A single trace must serve the whole word, so a rewrite must work at the same index in every test.")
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
    p.para("The table maps to a singleton unsafe exactly when that word problem has a positive answer. A safety test would decide it by negation. The choice of word length belongs to the trace. The finite compilation uses the rule list alone.")
    p.heading("Verification")
    p.para("Run ./standalone/check-reduction.sh with Lean 4.33.1. The source links point to proof revision 7db990e9e16b. The repository includes the independent sharp-witness checker and a complete audit. These are AI-assisted results. We make no priority claim.")
    finish(p, [("Sources", [("Dudenhefner and Rehof", DR), ("SSTS01", SSTS+"SSTS.v#L23-L38"),
                            ("Undecidability", SSTS+"SSTS_undec.v#L19-L25")]),
               ("Lean", [("Row rules", lean("Trace/Tables","Checks")), ("Tables", lean("SSTS/Source","ops")),
                         ("Coverage", lean("SSTS/Source","covered")), ("Both directions", lean("SSTS/Reduction","accepts_iff"))])])

    pdf.save()
    return stream.getvalue(), links


def check_pdf(data, links):
    reader = PdfReader(BytesIO(data), strict=True)
    if len(reader.pages) != PAGES:
        raise ValueError(f"Expected {PAGES} pages")
    actual = []
    keys = [TITLE, "each increment", "its own code", "failures can we",
            "free variable", "shared trace", "One call", "type tables", "extra arrow", "each letter"]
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
