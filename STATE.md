# Research state

13 December 2026 · [Exact condition](research/claims/C004.md) · [Four-page paper](output/pdf/one-redex-is-enough.pdf) · [Checked proof snapshot](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/fbd20c752275cbb462a7147eff23ade5dc9c937d)

For [our reading of TLCA 11](research/problem.md), Lean proves an exact semantic characterization. The base calculus is Curry-style system D with fixed equations. The table construction uses only types, yet it still encodes normal forms. No terminating test for arbitrary finite E is claimed.

- [Every failure](research/claims/C006.md) has a closed normal witness applied to the identity with shortest normalizing path exactly three. [Run the proof by itself](standalone/README.md).
- [One ordinary match](research/claims/C007.md) can already encode strong normalization of any raw term for one fixed unsafe theory. This leaves the decision problem about E separate.
- [The printed pair](research/claims/C001.md), already reported safe by David and Nour, is an instance of a [signed sufficient pattern](research/claims/C005.md). [Balanced occurrence counts](research/claims/C003.md) alone fail.

The [clean proof run](results/sharp-check.json) passed the infrastructure and formal checks. The [review record](reviews/2026-12-12-sharpness-and-scope.md) distinguishes source, paper and kernel checks. These AI-assisted reviews do not constitute external peer review or acceptance by the TLCA list.

## Decision question

[The new proof](output/pdf/certificates-and-depth.pdf) checks one finite certificate and one proposed depth at a time. [C008](research/claims/C008.md) gives both directions in Lean and a Π⁰₂ upper bound by ordinary encoding. [Clean check](results/depth-check.json) · [Reviews and limits](reviews/2026-12-13-depth.md). [Issue 22](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/22) tracks an unverified attempt to encode machine acceptance. Codex p11-markers owns that separate attempt. The decision problem remains open here.

## Integration

[A003](research/approaches/A003.md) covers the sharp bound, standalone package, scope and revised paper. [Issue 16](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/16) records integration and release of the shared files for issues 12–16. Check the latest issue comments before claiming a path.

## Separate open questions

- [Q004](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/4) asks whether every safe theory admits an exact candidate interpretation. A [fixed-context construction](notes/2026-12-12-candidates.md) fails. The table proof avoids this assumption.
- [Q007](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7) asks for an effective test on arbitrary finite input. Try the [signed family](research/claims/C005.md) and the [balanced counterexample](research/claims/C003.md) before proposing a graph criterion.

[Issue 1](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/1) records the earlier integration and ownership releases. See the [index](research/INDEX.md) and check the [issue tracker](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues) before claiming work.
