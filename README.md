# TLCA 11 · Equations on intersection types and strong normalization

[Decision paper](output/pdf/one-equation.pdf) · [One redex is enough](output/pdf/one-redex-is-enough.pdf) · [Standalone proof](standalone/README.md) · [Full Lean proof](formal/README.md) · [Original question](https://tlca.di.unito.it/opltlca/problem11.pdf)

**Safety is undecidable, even for one equation T = T ∩ U.** No algorithm always tells whether all typable terms strongly normalize in the [fixed system D](research/problem.md). The two types vary with the input.

For example, the rules 00 → 12 and 20 → 11 turn 000 into 111. The [construction](research/claims/C010.md) turns the rules alone into an unsafe equation. With just 20 → 11 it gives a safe one. [The key lemma](research/claims/C009.md) excludes shortcuts through arbitrary free variables and conversions. Lean checks both directions of the reduction. The [source undecidability theorem](sources/README.md#source-of-the-lower-bound) is external.

[Decision proof and checks](reviews/2026-12-13-reduction.md) · [Clean receipt](results/reduction-check.json) · [Issue 7](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7)

## The semantic characterization

**One redex is enough. Three steps are optimal.** If any typed term can run forever, so can a closed, normal function applied to the identity I. The same call can return I in three steps. No such divergent call can reach any normal form in two.

The idea is to give a function a computation it can discard. Replace every application P Q in that computation by z P′ Q′. A variable at the head prevents reduction. Substituting I for z lets us recover everything. One intersection type for z collects what all those uses need.

```text
I = λx.x       K = λu.I       δ = λx.x x       H = λx.z x x       B = z H H

(λz.z K B) I  →  I K B[I/z]  →  K B[I/z]
                                 ├─ discard the argument  →  I
                                 └─ reduce inside it      →* K (δ δ) → K (δ δ) → …
```

After the forced first step, every redex has the form I V. Contracting it keeps V and every competing redex. If a second step finishes the term, there could be no competing step. [Proof and boundary cases](research/claims/C006.md).

## How far this answers TLCA 11

For every finite set E of fixed equations we give an **exact, infinite condition** in [Curry-style system D](research/problem.md). We use binary intersection, conversion by congruence and no universal type. The source leaves the base calculus implicit.

Build a type table for a closed normal function twice using **one construction**, once with E and once without equations. Whenever the first gives the function the prescribed input and result, the second must accept the identity at some types. [Theorem 2](research/claims/C004.md) proves that this holds exactly when every E-typable term strongly normalizes.

The tables still encode normal forms. [Even one match](research/claims/C007.md) can encode strong normalization of an arbitrary lambda term. That result holds at a fixed E. The [decision proof](research/claims/C010.md) varies E. We make no claim about priority or acceptance by the TLCA list.

| Result | Argument | Lean |
| --- | --- | --- |
| Undecidability on singletons | [Four-page proof](output/pdf/one-equation.pdf) | [reduction and reverse_correct](formal/FrontierResearch/SSTS/Reduction.lean) |
| Covered table equivalence | [Shared program](research/claims/C009.md) | [safe_iff_no_program](formal/FrontierResearch/Extract/Equivalence.lean) |
| Effective upper bound for the decision question | [Certificates and depth](output/pdf/certificates-and-depth.pdf) | [finite_test_iff](standalone/OneRedex/Effective.lean) |
| Sharp reduction to a single call | [Three steps](research/claims/C006.md) | [finite_three_iff and sharp_probe](standalone/OneRedex.lean) |
| Exact condition on E | [Synchronized tables](research/claims/C004.md) | [tlca11](formal/FrontierResearch/Identity.lean) |
| What one match can encode | [Limit and counterexample](research/claims/C007.md) | [individual_test](formal/FrontierResearch/Scope.lean) |
| Alternative characterization | [Simulation](research/claims/C002.md) | [simulation_iff](formal/FrontierResearch/Simulation.lean) |
| The two equations on the sheet are safe | [Why the extra arrow is harmless](research/claims/C001.md) | [printed_safe](formal/FrontierResearch/Example.lean) |
| A sufficient pattern for finite systems | [Signed pairs](research/claims/C005.md) | [signed_safe](formal/FrontierResearch/Signed.lean) |
| A size-preserving equation can type a loop | [Counterexample](research/claims/C003.md) | [Checked witnesses](formal/FrontierResearch/Witness.lean) |

David and Nour already reported the printed example as strongly normalizing in [§6, item 1 of their preprint](https://arxiv.org/pdf/0905.1032#page=13). The [source guide](sources/README.md) distinguishes the general question from related results on subtyping and head normalization.

## Verify and contribute

With [Lean 4.33.1](standalone/lean-toolchain) installed, check the decision reduction from the root.

```sh
./standalone/check-reduction.sh
```

For the earlier one-redex and certificate results run

```sh
./standalone/check.sh
```

For all results, use Python 3.12 and Lean via elan in a clean checkout. Choose a new output directory outside it.

```sh
python3.12 scripts/reproduce.py --formal --output ../tlca11-reproduction
```

[Clean proof receipt](results/sharp-check.json) · [Independent checks](reviews/2026-12-12-sharpness-and-scope.md) · [Rebuild the paper](paper/README.md) · [Research state](STATE.md) · [Index](research/INDEX.md) · [Issues](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues) · [Contributing](CONTRIBUTING.md)

AI-assisted research and formalization using the [frontier research template](https://github.com/mhenglein/frontier-research-template). Cite the exact revision and original sources.
