# TLCA 11 · Which equations preserve normalization?

[**Read the paper**](output/pdf/tlca11.pdf) · [Main LaTeX](paper/tlca11.tex) · [Technical companion](output/pdf/tlca11-safety.pdf) · [Companion LaTeX](paper/tlca11-safety.tex) · [LaTeX download](https://mhenglein.github.io/TLCA-11-intersection-type-normalization/tlca11-latex.zip) · [Browse Lean proofs](https://mhenglein.github.io/TLCA-11-intersection-type-normalization/proofs.html) · [Results](docs/results.md) · [Verify](#verify) · [Cite](CITATION.cff)

**Safety is Π⁰₂-complete even for one equation.** One equation can ask whether a search succeeds on every input. Neither safe nor unsafe singletons are recognizable, even if the recognizer only has to be correct on valid one-equation inputs.

[TLCA 11](https://tlca.di.unito.it/opltlca/problem11.pdf) asks which equations preserve strong normalization. In [our Curry-style system D](research/problem.md) with fixed atoms, safety means that **every** typing, including an open one, has a subject with no infinite β-reduction. Equivalently, conversion types no new terms. The ordinary context and result type may change.

## From the claims to Lean

| Claim and ordinary proof | Checked declarations |
| --- | --- |
| [Safety adds no typable terms](research/claims/C027.md). The [type-table test](research/claims/C004.md) is infinite. | [`safe_iff_no_new_terms`](formal/FrontierResearch/Complete.lean#L88) · [`restricted_iff`](formal/FrontierResearch/Identity.lean#L50) |
| Safety is Π⁰₂-complete for [finite lists](research/claims/C026.md) and [singletons](research/claims/C030.md). | [`Total.pi_two_complete`](formal/FrontierResearch/Total/Completeness.lean#L14) · [`OneEquation.pi_two_complete`](formal/FrontierResearch/OneEquation/Degree.lean#L69) |
| Neither [safety](research/claims/C012.md) nor [unsafety](research/claims/C029.md) is recognizable on singletons. | [`no_singleton_recognizer`](formal/FrontierResearch/Counter/Diagonal.lean#L21) · [`no_unsafe_singleton_recognizer`](formal/FrontierResearch/OneEquation/Conflict.lean#L21) |
| [One safe equation has no exact candidate model](research/claims/C032.md#short-proof). | [`no_model`](formal/FrontierResearch/ShapeTest/Equation.lean#L47) · [`Short.separation`](formal/FrontierResearch/ShapeTest/Short.lean#L142) |
| [Two individually safe equations](research/claims/C031.md) together type `I δ δ`, which steps to the self-loop `δ δ`. | [`Short.union_unsafe`](formal/FrontierResearch/ShapeTest/Short.lean#L146) · [`Short.union_loop`](formal/FrontierResearch/ShapeTest/Short.lean#L152) |

The [short proof](research/claims/C032.md) uses the same equation as [§7 of the article](output/pdf/tlca11.pdf#page=11). Its [key step](formal/FrontierResearch/ShapeTest/Short.lean#L67) pairs the same actual argument with a variable to test two arrows. The excluded model uses [literal intersection and the specified arrow](formal/FrontierResearch/Sound.lean#L14).

[David and Nour, §6(1)](https://arxiv.org/pdf/0905.1032#page=13) already reported the [printed pair safe](formal/FrontierResearch/Example.lean#L21). The [comparison with tape computation](sources/README.md#exact-degree-for-finite-lists) is an ordinary argument.

## One term, two outcomes

Take `o = o → o`. Put `I = λx.x`, `W = λu.I` and `δ = λx.x x`. The identity can unlock a hidden loop inside an argument that W can discard.

<p align="center"><img width="560" src="site/paths.svg" alt="After two steps the same call can return I in one more step or reduce its argument to a loop."></p>

Here `H = λx.z x x`, `B = z H H`, `F = λz.z W B` and `B′ = B[I/z]`. Every unsafe theory has [a witness of this form](research/claims/C006.md) with a suitable hidden computation. [Three steps are optimal](standalone/OneRedex.lean#L10).

## Verify

To check the short proof alone (eight project modules), use [Lean 4.33.1](formal/lean-toolchain) from the repository root.

```sh
cd formal
lake build +FrontierResearch.ShapeTest.Short
lake env leanchecker --fresh FrontierResearch.ShapeTest.Short
cd ..
```

With [Lean 4.33.1](formal/lean-toolchain) and Python 3.12, run the complete library check and fresh kernel replay.

```sh
python3.12 scripts/check_formal.py
```

With Tectonic 0.17.0 and Python 3.12, follow the [setup instructions](paper/README.md#rebuild) and run `.venv/bin/python paper/build.py --check` to compare both PDFs with clean builds.

[Build both PDFs](paper/README.md#rebuild) · [Publication checks](reviews/2026-12-13-journal.md) · [Standalone Bash checks](standalone/README.md) · [Clean reproduction](docs/reproduction.md) · [Axiom inventory](formal/audit.json) · [Short proof review](reviews/2026-12-14-short.md) · [Clean audit](results/2026-12-14-short.json) · [Research state](STATE.md) · [Contribute](CONTRIBUTING.md)

[![Lean checks](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/actions/workflows/formal.yml/badge.svg?branch=main)](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/actions/workflows/formal.yml)

The sheet leaves the base rules implicit. These results apply to the stated rules. AI assisted with research, writing, formalization and internal review. No external peer review, priority or TLCA acceptance is claimed. [Sources](sources/README.md) · [Research template](https://github.com/mhenglein/frontier-research-template)
