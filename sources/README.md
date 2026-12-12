# Source guide

Checked 12 December 2026. The [statement](https://tlca.di.unito.it/opltlca/problem11.pdf) and the source of each result below have different roles.

- **Question.** Paweł Urzyczyn submitted problem 11 from the 1993 Gentzen meeting. The one-page version dated 4 February 2014 gives fixed equations, congruence and conversion. It leaves the underlying rules implicit.
- **Prior knowledge of the example.** René David and Karim Nour, [An arithmetical proof of the strong normalization for the λ-calculus with recursive equations on types](https://arxiv.org/pdf/0905.1032#page=13), arXiv version 7 May 2009, §6 item 1. They explicitly report strong normalization for the same example in system D. Their remark distinguishes this from their arithmetical proof for simple types. [Our proof](../research/claims/C001.md) uses complete lattices of candidates. It makes no claim about formalization in Peano arithmetic.
- **Recent overlap.** Olivier Laurent and Jui-Hsuan Wu, [Non-Wellfounded Derivations for Intersection Subtyping with Fixpoints](https://doi.org/10.4230/LIPIcs.FSCD.2026.22), FSCD 2026. The TLCA rows on pages 5 and 14 give the example with φ = a₂ and ψ = a₁. Their Theorems 15 and 16 compare presentations of subtyping. A subtyping inversion condition does not imply termination of every reduction.

## How to use the literature

Use the keys in [references.bib](references.bib). [PDF fingerprints](checksums.tsv) record the seven full texts checked on 12 December 2026. The filenames are suggested local names. No third-party PDFs are redistributed. To compare a downloaded file, use `shasum -a 256 filename.pdf`. A different checksum may indicate a different edition.

| Question | Read first | What transfers |
| --- | --- | --- |
| Is this the same example? | [tlca11](https://tlca.di.unito.it/opltlca/problem11.pdf), [davidnour2009, §6.1](https://arxiv.org/pdf/0905.1032#page=13) | David and Nour explicitly name system D. Their §2 Definitions 2–5 use simple recursive definitions with a designated variable on the left. We allow arbitrary fixed pairs, including two compound types. |
| What counts as positivity? | [mendler1991](https://doi.org/10.1016/0168-0072%2891%2990069-X), [davidnour2009, Definition 5](https://arxiv.org/pdf/0905.1032#page=3) | The polarity restriction tests types throughout a congruence class. The simple-type baseline is reported in the problem sheet. We verified the publisher record and the later discussion, not Mendler's full text. |
| Why use ordinary typings as witnesses? | [barenbaum2025, Corollary 4.1](https://arxiv.org/pdf/2503.09831#page=18) | A related Curry-style system characterizes strong normalization. Its proof uses an auxiliary calculus. [Our ordinary proof](../formal/FrontierResearch/Complete.lean) reconstructs the result for our own rules. |
| Can standard candidate interpretations be complete? | [cousineau2012, §1 and Theorem 4.14](https://lmcs.episciences.org/845/pdf#page=22) | Minimal deduction modulo, implication and universal quantification, with strengthened simultaneous expansion. Its theorem does not handle same-term intersection introduction. See the [failed construction](../notes/2026-12-12-candidates.md). |
| Does safety of subtyping solve the problem? | [laurentwu2026, §§2.4 and 5, Theorems 15–16](https://doi.org/10.4230/LIPIcs.FSCD.2026.22) | This is a different safety predicate on a BCD extension. The [Rocq instance](https://github.com/olaure01/islogic/blob/0154c70f27e824b89f0e8ce1a276d3bd4f831e1b/isbcd.v#L1057-L1068) proves `safe_subtyping_bcd ST_TLCA`. It contains a universal type and uses subsumption. Our target quantifies over full beta reduction. |
| Does sensibility suffice? | [sensible2026, Theorems 5.3, 5.5 and 5.19, §6](https://arxiv.org/pdf/2603.04004) | These results address head normalization in intersection theories. The converse about saturated interpretations assumes arrow soundness. Positive occurrences give a sufficient criterion in the stated class. Reduction inside an erased argument distinguishes strong normalization. |
| Is a signed path test known? | [galore2026, Definitions 14 and 16, Theorem 20](https://doi.org/10.1007/978-3-032-22730-0_13) | The characterization by an odd path with singleton target concerns sensibility for safe STTs, with restrictions on paths through intersections. It cannot be substituted for full normalization of arbitrary equations. |

## Further reading and implementations

The following are leads or bibliographic checks. No proof depends on them.

- [coppo1980](https://doi.org/10.1305/ndjfl/1093883253) and [ghilezan1996](https://doi.org/10.1305/ndjfl/1040067315) give the background to equation-free assignment. [bcd1983](https://doi.org/10.2307/2273659) develops the filter model setting. A table here collects all attainable results in each context. We do not assume filter-model laws or an order between arbitrary arrows.
- [bounded2026](https://doi.org/10.4230/LIPIcs.FSCD.2026.17) treats bounded inhabitation with vectors and information flow. This suggests a search parameter for [Q007](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7). We found no bound on the number of simultaneous demands required for this problem.
- [Trebor-Huang/sect](https://github.com/Trebor-Huang/sect/tree/4ee7ed859a8c22eb984d82edd16d5233cbb3f913) records an Agda formalization of the equation-free correspondence. The README and module map were checked. Neither external proof project was run.

## The three-step restriction

The ordinary characterization and the printed example have earlier sources above. We searched for the combination of a single redex, application to the identity, a normal function and shortest normalizing paths, including searches for factorization into two normal forms. We did not locate a source establishing the sharp restriction with all these hypotheses. This search was limited to accessible indexed text. We claim no priority for the underlying untyped encoding or the bound.

The two notions of termination matter here. The [worked example](../research/claims/C006.md) has a short path to I while also allowing infinite reduction inside an erased argument. [One ordinary match](../research/claims/C007.md) retains this distinction even at a fixed theory.

## Search scope

We compared the original PDF and HTML and searched for the exact title, submitter, displayed pair under renamed atoms, system D with recursive equations, positivity, filter semantics, deduction modulo, strong versus head normalization, and one-redex factorization. We checked arXiv records, publisher pages, linked references, public formalizations and recent TLCA work. No source located in this pass established the general strong-normalization criterion here. That finding does not establish priority. The most consequential overlap is the explicit 2009 statement about the example.

The author's FSCD manuscript has an older article number. The publisher assigns article 22 to Laurent and Wu, and article 17 to Dudenhefner, Schubert and Rehof. We use the final publisher pagination.

## Code provenance

[TLCA 12 at 640e51034](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/640e51034b547f65bfe92a5a3e16169ff4055ca4) by Marcus Henglein, MIT, 2026. Adapted [Problem5/Syntax and Lowering/{Subject, VariableSpine, TermCandidates}](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/640e51034b547f65bfe92a5a3e16169ff4055ca4/formal/FrontierResearch) for raw terms and reducibility. Removed the other type systems and weak normalization lemmas. The [audit script](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/640e51034b547f65bfe92a5a3e16169ff4055ca4/scripts/check_formal.py) and [fixture tests](https://github.com/mhenglein/TLCA-12-typability-hierarchy/tree/640e51034b547f65bfe92a5a3e16169ff4055ca4/tests/test_formal.py) use one fresh replay of the audited imports. This repository builds without importing TLCA 12. [License](../LICENSE).
