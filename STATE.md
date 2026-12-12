# Research state

12 December 2026 · [Main theorem](research/claims/C004.md) · [Paper](output/pdf/one-redex-is-enough.pdf) · [Proof source](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/formal)

Lean checks a necessary-and-sufficient condition for [our reading of the question](research/problem.md). It considers an unbounded class of tables built without any reduction relation. Every failure has a one-redex witness with a three-step path to I. [The printed example](research/claims/C001.md) is safe, as reported in 2009.

The [clean run](results/proof-check.json) passed the formal and infrastructure checks. No empirical experiments are required for these theorems. Two independent AI readers [checked the scope and the proofs](reviews/2026-12-12-source-and-proof.md). The result is a semantic characterization for system D. External peer review and any determination by the TLCA list are outside this record.

## Current work

[p11-sharp](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/16) owns [A003](research/approaches/A003.md), the proof split, sharpness attempt, paper, audit, independent reviews and ledgers. Status of the proposed new results is pending.

## Separate open questions

- [Q004](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/4) asks whether every safe theory admits an exact candidate interpretation. A [fixed-context construction](notes/2026-12-12-candidates.md) fails. The table proof avoids this assumption.
- [Q007](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7) asks for an effective test on arbitrary finite input. Try the [signed family](research/claims/C005.md) and the [balanced counterexample](research/claims/C003.md) before proposing a graph criterion.

[Issue 1](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/1) records integration and ownership releases. See the [index](research/INDEX.md) and check the [issue tracker](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues) before claiming work.
