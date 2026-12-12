# TLCA 11 · Equations on intersection types and strong normalization

[Read the four-page paper](output/pdf/one-redex-is-enough.pdf) · [Check the theorem in Lean](formal/FrontierResearch/Identity.lean) · [Original problem](https://tlca.di.unito.it/opltlca/problem11.pdf)

**One redex is enough.** If any typed term can run forever, a closed function with no reductions inside it can do so when applied to the identity I = λx.x. Yet the same call can return I in three steps.

```text
(λz. z (λu.I) B) I  →  I (λu.I) B[I/z]  →  (λu.I) B[I/z]  →  I
```

The last step discards the argument. Reducing inside it instead can expose an entire divergent computation. To hide that computation in a normal form, replace each application P Q by z P′ Q′. One intersection type for z serves every call.

## The general result

For every finite set of fixed equations E, [the main theorem](research/claims/C004.md) gives a necessary and sufficient condition using only operations on types. Build two tables by the same rules, with and without the equations. At arity zero, whenever the first admits the prescribed identity input and fixed result, the second must admit *some* match with the identity.

This is an **infinite characterization**. The family of tests encodes normal forms. We do not have a terminating algorithm for arbitrary E. The [source](research/problem.md) leaves the base rules implicit. We use Curry-style system D with binary intersection, no universal type, and conversion by congruence. We make no claim about priority or acceptance by the TLCA list.

| Result | Read | Check |
| --- | --- | --- |
| Exact condition and the three-step reduction | [Proof](research/claims/C004.md) | [tlca11 and three_iff](formal/FrontierResearch/Identity.lean) |
| Alternative characterization by simulation | [Proof](research/claims/C002.md) | [simulation_iff](formal/FrontierResearch/Simulation.lean) |
| The two equations on the problem sheet are safe | [Why the extra arrow is harmless](research/claims/C001.md) | [printed_safe](formal/FrontierResearch/Example.lean) |
| A whole family of finite sufficient certificates | [Signed pairs](research/claims/C005.md) | [signed_safe](formal/FrontierResearch/Signed.lean) |
| A size-preserving equation can still type a loop | [Counterexample](research/claims/C003.md) | [Negative and positive controls](formal/FrontierResearch/Witness.lean) |

David and Nour already reported the printed example as strongly normalizing in [§6 of their 2009 preprint](https://arxiv.org/pdf/0905.1032#page=13). The [source guide](sources/README.md) distinguishes that result from the general question and from recent results on subtyping and head normalization.

## Reproduce and contribute

Use Python 3.12 and [Lean 4.33.1](formal/lean-toolchain) via elan. From a clean checkout run

```sh
python3.12 scripts/reproduce.py --formal --output ../tlca11-reproduction
```

Choose a new output directory outside the checkout. The [proof receipt](results/proof-check.json) records the formal and infrastructure checks separately. [Independent checks](reviews/2026-12-12-source-and-proof.md) · [Lean guide](formal/README.md) · [Rebuild the paper](paper/README.md) · [State](STATE.md) · [Index](research/INDEX.md) · [Issues](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues) · [Contributing](CONTRIBUTING.md)

AI-assisted research and formalization using the [frontier research template](https://github.com/mhenglein/frontier-research-template). Cite the exact revision and the original sources.
