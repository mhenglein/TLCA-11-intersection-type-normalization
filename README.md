# TLCA 11 · Which equations preserve normalization?

[**Read the paper**](output/pdf/tlca11.pdf) · [Technical companion](output/pdf/tlca11-safety.pdf) · [Browse Lean proofs](https://mhenglein.github.io/TLCA-11-intersection-type-normalization/proofs.html) · [Results](docs/results.md) · [Verify](#verify) · [Cite](CITATION.cff)

**A finite set of equations is safe exactly when every term it types already has an ordinary intersection typing.** The term must stay the same. Its context and type may change.

The [original problem](https://tlca.di.unito.it/opltlca/problem11.pdf) asks for a condition. We give an [exact, infinite test on type tables](research/claims/C004.md). It suffices to compare typings of closed normal functions applied to the identity. The [pair on the problem sheet is safe](research/claims/C001.md), as [David and Nour reported in §6](https://arxiv.org/pdf/0905.1032#page=13).

We use [Curry-style system D](research/problem.md) with fixed atoms and conversion by congruence. The sheet leaves the base typing rules implicit. Safety requires **every** β-reduction to terminate, including steps under a lambda or inside a discarded argument.

[Main LaTeX](paper/tlca11.tex) · [Companion LaTeX](paper/tlca11-safety.tex) · [Download the sources](https://mhenglein.github.io/TLCA-11-intersection-type-normalization/tlca11-latex.zip) · [Build both PDFs](paper/README.md#rebuild)

## One term, two outcomes

Take `o = o → o`. Put `I = λx.x`, `W = λu.I` and `δ = λx.x x`. The identity can unlock a hidden loop inside an argument that W can discard.

<p align="center"><img width="560" src="site/paths.svg" alt="After two steps the same call can return I in one more step or reduce its argument to a loop."></p>

Here `H = λx.z x x`, `B = z H H`, `F = λz.z W B` and `B′ = B[I/z]`. Every unsafe theory has [a witness of this form](research/claims/C006.md) with a suitable hidden computation. Three steps are optimal.

## Can a program decide safety?

**No.** Safety of arbitrary finite lists is [Π⁰₂-complete](research/claims/C026.md). One finite list can require a search to succeed on every input. Neither safety nor failure has a general recognizer. [Recognition of unsafe single equations](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/86) remains open.

## Verify

With [Lean 4.33.1](formal/lean-toolchain) and Python 3.12, run the complete library check and fresh kernel replay.

```sh
python3.12 scripts/check_formal.py
```

[Standalone Bash checks](standalone/README.md) · [Clean reproduction](docs/reproduction.md) · [Axiom inventory](formal/audit.json) · [Review](reviews/2026-12-13-release.md) · [Research state](STATE.md) · [Contribute](CONTRIBUTING.md)

[![Lean checks](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/actions/workflows/formal.yml/badge.svg?branch=main)](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/actions/workflows/formal.yml)

AI assisted with research, writing, formalization and review. No external peer review, priority or TLCA acceptance is claimed. [Sources](sources/README.md) · [Research template](https://github.com/mhenglein/frontier-research-template)
