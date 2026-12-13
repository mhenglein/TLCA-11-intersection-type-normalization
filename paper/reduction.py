"""Four pages on the decision problem. Reuse the companion's pinned fonts and grid."""
from io import BytesIO
from pathlib import Path
from hashlib import sha256
import argparse
import os
from pypdf import PdfReader
from reportlab.pdfgen import canvas
import build as b

TITLE = "Safety is undecidable for one equation"
OUT = b.ROOT / "output/pdf/one-equation.pdf"
REV = "026f40deea5f4f5015c7d2ce7416e6a1e337c563"
DR = "https://github.com/mrhaandi/lambda-cap/blob/3b08f0d5d693355b967d26f7560890da030458c8/MainResult.v#L19-L51"
APPENDIX = "https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/55555792a5419a6f4583de4be7423c9d7c9fb31a/research/claims/"
SSTS = "https://github.com/uds-psl/coq-library-undecidability/blob/11c41e0637f0c5219ad1c4c92d11609b7e072c31/theories/StringRewriting/"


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

    p = page(1, "Decision problem   /   system D", TITLE)
    p.para("Theorem. No algorithm decides whether every typable term strongly "
           "normalizes, even for one equation of the form T = T ∩ U. "
           "The pair of finite types varies with the input rule list.", lead=True)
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
    p.para("Here is a one-slot example. Give a Stop input e the label A and ask "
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
    p.para("We adapt the parallel checks of Dudenhefner and Rehof. Page 2 turns "
           "an undecidable word problem into these tables. Pages 3 and 4 prove the "
           "equivalence above. A safety algorithm would decide the word problem "
           "by one call and negation. Neither the width nor a run is input to the map.")
    p.para("Lean verifies the reduction in both directions. We use the existing "
           "undecidability theorem linked on page 2. The two appendices below give full proof details.")
    finish(p, [("Source", [("Original question", b.TLCA), ("Rules", b.core("Rules","Has")),
                           ("Conversion", b.core("Rules","Equal")), ("Full table proof", APPENDIX+"C009.md"),
                           ("Full reduction", APPENDIX+"C010.md")]),
               ("Lean", [("Main equivalence", lean("Extract/Equivalence","safe_iff_no_program")),
                         ("Reduction", lean("SSTS/Reduction","reduction")),
                         ("Decision transfer", lean("SSTS/Reduction","reverse_correct"))])])

    p = page(2, "Source reduction", "A row for each letter")
    p.para("SSTS01 asks whether some nonempty word of zeros can become all ones. "
           "A finite list gives rules ab → cd on natural numbers. Apply a rule to "
           "any adjacent pair. For example, 00 → 12 and 20 → 11 give 000 → 120 → 111.")
    p.para("A program is a finite list of Grow and Move instructions ending in Stop. "
           "Each instruction names one slot. All tests read the same program. A demand "
           "(r,A) pushes a marker of role r at index 0 and asks for label A. Older "
           "indices increase by one. Grow at A "
           "chooses a row for A and tests the suffix on every demand in that row. "
           "Move at A uses a row (r,B,A), checks role r at a marker index named by "
           "the program, then tests the suffix at B. Stop lists allowed labels. "
           "Use nonempty bundles and tables. Include a fixed marker slot for each "
           "role used by Move (coverage).")
    p.heading("Choose a length")
    p.para("Start with demands (D,P) and (D,Z), one position and a guard. "
           "Use roles L,R,D. Give the two Grow slots exactly these rows.")
    for row, cells in enumerate([("Parent", "First P", "Other M", "Guard Z"),
                                 ("Expand", "(R,M)", "(D,M)", "(L,P) and (D,Z)"),
                                 ("Start", "(D,0)", "(D,0)", "(D,G)")]):
        for j, cell in enumerate(cells):
            p.put(b.L + [0, 147, 275, 413][j], p.y, cell,
                  "Bold" if j == 0 or row == 0 else "Sans", 11.4,
                  b.SEA if row == 0 else b.INK, "left" if j == 0 else "center")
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
    finish(p, [("Sources", [("Dudenhefner and Rehof", DR), ("SSTS01", SSTS+"SSTS.v#L23-L38"),
                            ("Undecidability", SSTS+"SSTS_undec.v#L19-L25")]),
               ("Lean", [("Row rules", lean("Trace/Tables","Checks")), ("Tables", lean("SSTS/Source","ops")),
                         ("Coverage", lean("SSTS/Source","covered")), ("Both directions", lean("SSTS/Reduction","accepts_iff"))])])

    p = page(3, "The two interpretations", "What can a free variable fake?")
    p.para("Build T as an arrow chain, last slot outermost. Use distinct fresh atoms for "
           "labels and roles. A bundle of demands means the intersection of r → A "
           "over its entries. The final result is the initial bundle. Intersect the "
           "rows of each slot in fixed order using binary meets. Stop contributes A, Move contributes r → B → A, and "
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
           "put ordinary names on odd indices. Copy any real argument onto the odd indices. "
           "Every realization restores it unchanged. Conversely pull the realization back along the renaming.")
    finish(p, [("Lean", [("Slot types", lean("Trace/Tables","symbolic")), ("Program typing", lean("Trace/Compile","program_typed")),
                        ("Reduction", lean("Trace/Run","accepted_unsafe"))]),
               ("Model", [("Inert terms", lean("Marker/Real","Inert")), ("Arrows", lean("Marker/World","point_arrow")),
                          ("Transfer", lean("Marker/Transfer","transfer"))])])

    p = page(4, "The converse", "Recover one shared program")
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
    if actual != links or len(links) != 29:
        raise ValueError("Check annotations")
    if args.check:
        if data != OUT.read_bytes():
            raise SystemExit("Rebuild with python3 paper/reduction.py")
    else:
        OUT.write_bytes(data)
    print(f"PASS  4 pages, {len(links)} links, SHA-256 {sha256(data).hexdigest()}")
