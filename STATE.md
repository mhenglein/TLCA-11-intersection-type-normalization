# Research state

13 December 2026 · [Exact condition](research/claims/C004.md) · [Four-page paper](output/pdf/one-redex-is-enough.pdf) · [Checked proof snapshot](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/fbd20c752275cbb462a7147eff23ade5dc9c937d)

For [our reading of TLCA 11](research/problem.md), Lean proves an exact semantic characterization. The base calculus is Curry-style system D with fixed equations. The table construction uses only types, yet it still encodes normal forms. The separate decision problem is undecidable.

- [Every failure](research/claims/C006.md) has a closed normal witness applied to the identity with shortest normalizing path exactly three. [Run the proof by itself](standalone/README.md).
- [One ordinary match](research/claims/C007.md) can already encode strong normalization of any raw term for one fixed unsafe theory. This leaves the decision problem about E separate.
- [The printed pair](research/claims/C001.md), already reported safe by David and Nour, is an instance of a [signed sufficient pattern](research/claims/C005.md). [Balanced occurrence counts](research/claims/C003.md) alone fail.

The [clean proof run](results/sharp-check.json) passed the infrastructure and formal checks. The [review record](reviews/2026-12-12-sharpness-and-scope.md) distinguishes source, paper and kernel checks. These AI-assisted reviews do not constitute external peer review or acceptance by the TLCA list.

## Decision question resolved

**No total algorithm decides safety, even for a single equation T = T ∩ U.** [Q007](research/questions/Q007.md) · [Four-page decision paper](output/pdf/one-equation.pdf) · [Proof snapshot](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/026f40deea5f4f5015c7d2ce7416e6a1e337c563)

[A005](research/approaches/A005.md) turns a finite list of adjacent rewrite rules into one equation. [C009](research/claims/C009.md) proves that a covered table accepts exactly when its equation is unsafe. [C010](research/claims/C010.md) proves the reduction from SSTS01. Lean checks the singleton map, both implications and answer reversal. [Source theorem and coding scope](sources/README.md#source-of-the-lower-bound) · [Clean verification](results/reduction-check.json) · [Review](reviews/2026-12-13-reduction.md).

[The earlier certificate argument](output/pdf/certificates-and-depth.pdf) checks one finite packet and a proposed depth. [C008](research/claims/C008.md) gives a Π⁰₂ upper bound. We do not claim a matching lower bound.

## Integration

[Issue 7](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7) records the integrated revisions, checks and release of the decision work. [Issue 16](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/16) covers the earlier sharp bound and paper. Check the latest issue comments before claiming a path.

## Separate open question

- [Q004](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/4) asks whether every safe theory admits an exact candidate interpretation. A [fixed-context construction](notes/2026-12-12-candidates.md) fails. The table proof avoids this assumption.

[Issue 1](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/1) records the earlier integration and ownership releases. See the [index](research/INDEX.md) and check the [issue tracker](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues) before claiming work.
