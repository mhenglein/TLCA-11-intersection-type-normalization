"""Build and check the two-page decision problem note with the companion's layout."""
import argparse
import os
from io import BytesIO
from pathlib import Path
from hashlib import sha256

from pypdf import PdfReader
from reportlab.pdfgen import canvas
import build as b

OUT = b.ROOT / "output/pdf/certificates-and-depth.pdf"
TITLE = "How deep can a typed term reduce?"
PROOF = "44aa3178c5ab3b733e50304c4b6b837250fc588b"
EGZ = "https://arxiv.org/pdf/0902.4723#page=10"


def compose():
    b.LOCAL = b.LOCAL.rsplit("/", 2)[0] + "/" + PROOF + "/"
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=b.A4, invariant=1, pageCompression=1, lang="en")
    pdf.setCreator("TLCA 11 project / paper/depth.py")
    pdf.setTitle(TITLE)
    pdf.setAuthor("TLCA 11 project")
    p = b.Page(pdf, 1, "The decision question", TITLE, links)
    p.para("For each proposed typing proof, check the proof and look for a depth "
           "that no reduction reaches. Both checks at a given depth terminate. "
           "The depth can depend on the proof.", lead=True)
    p.heading("Theorem   /   A bound for each valid proof")
    p.para("A finite set E of fixed type equations is safe if, whenever some finite "
           "context assigns some type to a term, that term strongly normalizes. A packet p gives "
           "a context, a term M, a type and a proposed proof. Write R(E,p,k) when the "
           "proof is invalid or M admits no sequence of exactly k beta steps.")
    p.math("E is safe    ⇔    for every packet p, some k ≥ 0 satisfies R(E,p,k).", highlight=True)
    p.para("Coding corollary (on paper only). R is computable. Safety lies in Π⁰₂, one universal number "
           "quantifier followed by one existential quantifier with a decidable test. "
           "This leaves decidability and any matching lower bound open.")
    p.para("For a single valid packet, try k = 0, 1, 2, … in order. This search "
           "halts exactly when its term strongly normalizes. It can run forever. "
           "There are also infinitely many packets even when E is empty.")
    p.heading("Worked example on paper   /   Two paths")
    p.math("I = λx.x          δ = λx.x x          Ω = δ δ          M = (λu.I) Ω")
    p.para("Take E = {o = o → o}. From x : o obtain x : o → o, so x x : o. "
           "Hence δ : o → o and by conversion δ : o. Application gives Ω : o, "
           "so M has type o → o with u assigned o.")
    p.para("At the root M reduces to I. In the argument Ω reduces to itself, giving "
           "M again. Repeat that step k times for any k. Every valid proof of M fails "
           "the depth test at every k. For I alone, k = 1 works.")
    p.heading("Which rules are covered?")
    p.para("We use Curry-style system D on pure, possibly open lambda terms. Types "
           "are atoms, arrows and binary intersections. There is no universal type or "
           "subtyping. Conversion changes only the result type by the least congruence "
           "containing E. Atoms are fixed, with no substitution instances. The original "
           "question asks for a condition and leaves the base rules implicit.")
    p.finish([("Source", [("TLCA 11", b.TLCA), ("System D", b.core("Rules","Has")),
                          ("Safety", b.core("Rules","FiniteSafe"))]),
              ("Lean", [("Main equivalence", b.core("Effective","finite_test_iff")),
                        ("Ω packet", b.core("Effective","loop_control")),
                        ("First steps of M", b.core("Effective","finite_controls"))])],
             date="13 December 2026", pages=2)

    p = b.Page(pdf, 2, "Proof", "Two finite trees", links)
    p.heading("1   /   Check the proposed derivation")
    p.para("Use de Bruijn indices, counting binders from zero. Check that all free "
           "indices fit the context. Read the tree from its conclusion. A variable "
           "requires its declared type. For a lambda at A → B check the body at B "
           "with A added first. At application record the domain A and check the "
           "function at A → B and its argument at A for a claimed result B.")
    p.para("For an intersection check both types on the same term in the same "
           "context. For either projection store the discarded type and check the "
           "whole intersection. For conversion store the old type and check both "
           "its typing and an equality tree.")
    p.para("Equality leaves test membership in E or reflexivity. Symmetry reverses "
           "the goal. Transitivity records the middle type. Arrow and intersection "
           "congruence check both children. Reject wrong shapes. Each call descends "
           "a finite tree. Each successful node implements its rule, proving soundness "
           "by induction. Conversely every rule supplies exactly the data just listed, "
           "so induction on derivations gives a passing tree.")
    p.heading("2   /   Check the reduction tree")
    p.para("List the immediate reducts of M. A variable has none. Under a lambda "
           "rebuild the binder over each body reduct. In an application reduce either "
           "child or contract the root if the function is a lambda, substituting without "
           "capture. These cases exhaust full beta reduction and give a finite list.")
    p.math("D(0,M) = false             D(k+1,M) = ∧ { D(k,N) | M → N }")
    p.para("The empty conjunction is true. Induction on k gives exactly the absence "
           "of a path of length k. A longer path would have such a prefix. Conversely, "
           "induct on accessibility of M in the reduction tree. Each child has a bound. "
           "Take the maximum of these finitely many bounds, using zero for no children, "
           "then add one. Thus some k works exactly for strongly normalizing M.")
    p.heading("3   /   Put the checks together")
    p.para("Safety supplies k for every valid packet. Invalid ones pass at zero. "
           "Conversely each typing has a valid packet, so its bound proves termination. "
           "To encode E and p separately, write constructor tags and indices as unary "
           "blocks ending in zero, in prefix order with list and pair constructors. "
           "Prepend a one and read in binary. Zero, bad tags, incomplete or trailing "
           "data give invalid codes. Reject invalid E, pass invalid p at zero. Every packet occurs. "
           "Lean proves the packet statement. Number coding is separate.")
    p.finish([("Lean", [("Equality", b.core("Certificates","conversion_iff")),
                        ("Typing", b.core("Certificates","derivation_iff")),
                        ("Children", b.core("Depth","mem_next")),
                        ("Bound", b.core("Depth","strong_iff"))]),
              ("Related", [("Endrullis, Geuvers and Zantema, §3, first-order rewriting", EGZ)])],
             date="13 December 2026", pages=2)
    pdf.save()
    return stream.getvalue(), links


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true")
    cli.add_argument("--fonts", type=Path)
    args = cli.parse_args()
    os.environ["SOURCE_DATE_EPOCH"] = "1797120000"
    b.fonts(args.fonts)
    data, links = compose()
    reader = PdfReader(BytesIO(data), strict=True)
    actual = []
    for page, key in zip(reader.pages, (TITLE, "Two finite trees"), strict=True):
        text = page.extract_text()
        if key not in text or "\ufffd" in text or len(text) < 1200:
            raise ValueError("Bad PDF text")
        actual.extend(ref.get_object()["/A"]["/URI"] for ref in page["/Annots"])
    if actual != links or len(links) != 11:
        raise ValueError("Bad link annotations")
    if args.check:
        if data != OUT.read_bytes():
            raise SystemExit("Rebuild with python3 paper/depth.py")
    else:
        OUT.write_bytes(data)
    print(f"PASS  2 pages, {len(links)} links, SHA-256 {sha256(data).hexdigest()}")
