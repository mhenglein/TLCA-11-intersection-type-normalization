"""Four pages on the decision problem. Reuse the companion's pinned fonts and grid."""
from io import BytesIO
from pathlib import Path
from hashlib import sha256
import argparse
import os
from pypdf import PdfReader
from reportlab.pdfgen import canvas
import build as b

TITLE = "One equation can hide a tape"
OUT = b.ROOT / "output/pdf/one-equation.pdf"
REV = "53dff475f8be9c741b4f4653f0073cb606451826"
DR = "https://arxiv.org/pdf/1705.06070#page=3"
EGZ = "https://arxiv.org/pdf/0902.4723#page=8"
DETAIL = "https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/d1913dae0688219dcb6c38ff8869d8b09d1bfca1/notes/2026-12-13-tape.md"


def compose():
    b.LOCAL = b.LOCAL.rsplit("/", 2)[0] + "/" + REV + "/"
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=b.A4, invariant=1, pageCompression=1, lang="en")
    pdf.setCreator("TLCA 11 project / paper/reduction.py")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 11 project")
    lean = b.lean

    def page(i, topic, title):
        return b.Page(pdf, i, topic, title, links)

    def finish(p, rows):
        p.finish(rows, date="13 December 2026")

    p = page(1, "Decision problem   /   research draft", TITLE)
    p.para("Theorem. No algorithm decides whether every typable term strongly "
           "normalizes, even for one equation of the form T = T ∩ U. "
           "The pair of finite types varies with the input machine.", lead=True)
    p.para("Use Curry-style system D on pure, possibly open lambda terms. Types are "
           "atoms, arrows and binary intersections. Use lookup, arrow introduction "
           "and elimination, both projections and intersection introduction on the "
           "same term. Conversion changes a result type by the least congruence "
           "containing the equation. Atoms are fixed. No top, subtyping or substitution "
           "instances. Safety covers every type and finite context, with beta steps everywhere.")
    p.heading("The idea   /   Read one program in two ways")
    p.para("Take finite tables checking a program against many demands at once. "
           "T tests its instructions. U lets us run it on arguments that pass a value "
           "along until the program returns it. A successful program returns δ = λx.x x. "
           "The equation lets us use the result as both function and argument.")
    p.math("A covered table has a shared program    ⇔    { T = T ∩ U } is unsafe.", highlight=True)
    p.para("Here is the smallest example. Give a Stop input e the label A and ask "
           "for A under a fresh marker of role L. Then λe y.e has T = A → L → A. "
           "For a fresh atom n set N = n ∩ (n → n), H = N → n and "
           "Y = (H → H) ∩ (N → N). Now U = H → Y → N.")
    p.para("Convert to T ∩ U and project U. Supply δ : H and I = λx.x : Y. The result "
           "V has type N and reduces to δ. Hence V V has type n and reduces to δ δ, "
           "which contracts to itself.")
    p.heading("Why the converse is harder")
    p.para("A free variable can have any requested type. So a T-typing by itself "
           "cannot certify a run. We prove that, in the absence of a shared program, "
           "every apparent shortcut gives a result that is harmless under application. "
           "This validates the whole equation, including conversions inside arrows.")
    p.para("The construction of T and U uses finite lists alone. Given a safety "
           "decider, compile a machine, ask once and reverse its answer. This "
           "would decide halting on a blank tape.")
    p.para("Lean checks the displayed equivalence for the covered tables defined "
           "next. The reduction from machines on page 2 is a separate paper proof.")
    finish(p, [("Source", [("Original question", b.TLCA), ("Rules", b.core("Rules","Has")),
                           ("Conversion", b.core("Rules","Equal"))]),
               ("Lean", [("Main equivalence", lean("Extract/Equivalence","safe_iff_no_program")),
                         ("Coverage", lean("Extract/Program","Covered")),
                         ("Two demands", lean("Trace/Controls","split_control"))])])

    p = page(2, "Source reduction", "A row for each tape cell")
    p.para("Use three roles L,R,D and disjoint labels. A demand (r,A) asks for "
           "label A with a new marker of role r. A finite program chooses one instruction "
           "slot at each step, shared by all rows. A Stop lists accepted labels. A "
           "Grow row for A requests a nonempty list of demands on the same child. "
           "A Move row (r,B,A) requires one common marker index of role r and a common child "
           "at B. Use nonempty finite tables. Include a fixed marker for each role "
           "used by a Move (coverage).")
    p.heading("Grow a finite tape before taking the first step")
    p.para("Adapt Dudenhefner and Rehof’s parallel typings. Use labels F,M,P,Z for "
           "first, middle, penultimate and last. Begin with demands (L,F),(R,P),(D,Z). "
           "Each column below gives the child demands of one Grow instruction. "
           "Write b for blank, q for the initial state.")
    for row, cells in enumerate([("Parent", "F", "M", "P", "Z"),
                                 ("Grow", "D : F", "D : M", "L : M", "R : P and D : Z"),
                                 ("Start", "D : [q,b]", "D : b", "L : b", "R : b")]):
        for j, cell in enumerate(cells):
            p.put(b.L + [0, 122, 220, 314, 432][j], p.y, cell,
                  "Bold" if j == 0 or row == 0 else "Sans", 11.4,
                  b.SEA if row == 0 else b.INK, "left" if j == 0 else "center")
        p.y += 19
    p.y += 6
    p.para("At width w the labels are F, then w−3 copies of M, then P,Z. The w−2 "
           "markers each give L,R at consecutive cells and D elsewhere, in order. "
           "Grow duplicates the last row, where all old markers give D, and adds "
           "the next edge. Start adds the last edge and gives the initial blank tape. "
           "Only these instructions apply, so a finite success must use Start.")
    p.heading("Read a run from the common child")
    p.para("For a transition (p,a) writing d and moving right in state t, give its "
           "Move slot the rows below for every symbol c. For left interchange L and R.")
    p.math("(L,d,[p,a])                (R,[t,c],c)                (D,c,c)")
    p.para("The marked cell forces the instruction and endpoint. Every other cell "
           "forbids that endpoint, excluding a fixed marker. The chosen edge must "
           "exist and forces the next configuration. Stop lists all unmarked symbols "
           "and all symbols marked by the final state. Thus success gives acceptance. "
           "Conversely any accepting run fits some w ≥ 3. Use w−3 Grows, Start, "
           "the indicated moves and Stop. The tables do not depend on w.")
    p.para("For instance, at width 3 skip Grow. The first edge has roles L,R,D "
           "and Start adds D,L,R. A first right move must choose the first edge.")
    p.para("Blank-tape halting reduces to this one-sided machine. Fold positions "
           "i and −i−1 onto cell i+1 for i ≥ 0. Mark cell 1. Switch tracks there by "
           "moving right and back. Replace a missing transition by a move to acceptance.")
    finish(p, [("Sources", [("Dudenhefner and Rehof, §3", DR),
                            ("Halting, Lemma 2.15", EGZ), ("Full tape proof", DETAIL)]),
               ("Lean", [("Slots", lean("Trace/Tables","Slot")), ("Program", lean("Trace/Tables","Code")),
                         ("Row rules", lean("Trace/Tables","Checks")), ("Acceptance", lean("Trace/Tables","Accepts"))])])

    p = page(3, "The two interpretations", "What can a free variable fake?")
    p.para("Build T as an arrow chain over the slots. Use distinct atoms for "
           "labels and roles. A bundle of demands means the intersection of r → A "
           "over its entries. The final result is the initial bundle. Intersect the "
           "rows of each slot. Stop contributes A, Move contributes r → B → A, and "
           "Grow contributes its child bundle → A. A fixed marker has its role.")
    p.para("Use the same slots in U, replacing a fixed marker by Y, Stop by H, "
           "Grow by K and Move by W. The result is Y → N. Define")
    p.math("K = ((Y → H) → H) ∩ ((Y → N) → N)",
           "W = (Y → H → H) ∩ ((H → N) → H → N) ∩ (Y → N → N)")
    p.para("Abstract the slots and initial marker. Use e for Stop, g (λy.child) "
           "for Grow and t y child for Move. Induction on a successful program types "
           "it at T by projection and pairing on identical syntax. Convert as on page 1. "
           "Supply I, δ, λf.f I and λm v.m v respectively, then I. Each has its U "
           "input type by the displayed arrows. Each marker becomes I, so induction "
           "reduces the result to δ and page 1 gives a loop.")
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
           "put ordinary names on odd indices. This supplies any real argument "
           "unchanged. Conversely pull the realization back along the renaming.")
    finish(p, [("Lean", [("Slot types", lean("Trace/Tables","symbolic")), ("Program typing", lean("Trace/Compile","program_typed")),
                        ("Reduction", lean("Trace/Run","accepted_unsafe"))]),
               ("Model", [("Inert terms", lean("Marker/Real","Inert")), ("Arrows", lean("Marker/World","point_arrow")),
                          ("Transfer", lean("Marker/Transfer","transfer"))])])

    p = page(4, "The converse", "Recover one shared program")
    p.para("Give roles and labels finite proof trees. Both admit an ordinary variable "
           "head with robust arguments. A role also admits a bare matching marker. "
           "A label admits exactly the Stop, Grow and Move rules on page 2 with "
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
           "The marker tree therefore reaches a bare marker at the same index in all "
           "rows. Recurse on the child. Map old operator and marker indices to fixed "
           "slots of their labels, possible by coverage, and new ones to their binders. "
           "This extracts one program. Without one, T implies U, validating T = T ∩ U.")
    p.para("Coverage matters even for markers already in the world. Assign one "
           "fixed slot per usable old label. New markers are tracked by position, "
           "so their roles can vary from cell to cell without changing the program.")
    finish(p, [("Lean", [("Trees", lean("Probe/Trees","Cell")), ("Probes", lean("Probe/Slots","slot_typed")),
                         ("Substitution", lean("Marker/Sound","Valid.fundamental")), ("Safety", lean("Marker/Sound","Valid.safe"))]),
               ("Proof", [("Common marker", lean("Extract/Invert","shared_role")),
                          ("Extraction", lean("Extract/Program","extract")),
                          ("Goal", lean("Extract/Equivalence","demand_test")),
                          ("Safe control", lean("Extract/Equivalence","split_safe"))])])
    pdf.save()
    return stream.getvalue(), links


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fonts", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    os.environ["SOURCE_DATE_EPOCH"] = "1797120000"
    b.fonts(args.fonts)
    data, links = compose()
    reader = PdfReader(BytesIO(data), strict=True)
    actual = []
    for page, key in zip(reader.pages, [TITLE, "Grow", "Inert terms", "Recover one"], strict=True):
        text = page.extract_text()
        if key not in text or "\ufffd" in text or len(text) < 1300:
            raise ValueError("Text check failed for " + key)
        actual.extend(ref.get_object()["/A"]["/URI"] for ref in page["/Annots"])
    if actual != links or len(links) != 27:
        raise ValueError("Check annotations")
    if args.check:
        if data != OUT.read_bytes():
            raise SystemExit("Rebuild with python3 paper/reduction.py")
    else:
        OUT.write_bytes(data)
    print(f"PASS  4 pages, {len(links)} links, SHA-256 {sha256(data).hexdigest()}")
