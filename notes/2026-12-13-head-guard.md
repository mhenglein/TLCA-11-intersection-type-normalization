# Separating infinite reduction from finite cycles

13 December 2026 · [issue 55](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/55) · base d43f8aa068cea17319d1259c5a22a2c07aa4fb73 · codex/p11-headguard

## Plan

Take three distinct atoms X, q, r. Write L ≤ R for the single ground equation L = L ∩ R. Use X → r ≤ X, X ≤ X → q and r ≤ q. Only the original typing and conversion rules apply.

1. Under h of type q → r, type D D for D = λx.h(x x). Iterate the inner step at increasing depth.
2. Prove lambda inversion by tracking a typing of the body at every arrow and at X. At X the body must have r under X. Prove stability under the whole congruence and subject reduction.
3. Interpret X and q without restrictions and r by weak head termination. Keep those tests when strengthening X to functions weakly head terminating on every argument, and q to weak head termination. Prove that every typable term weakly head terminates.
4. Prove that arbitrary steps cannot increase the number of weak head steps to a head form. Root contraction strictly decreases it. Project any remaining cycle into a proper subterm. This must apply after any finite stem.
5. As a negative control add q ≤ r and check the self-step of Ω. Failure of the cycle criterion would leave the general recognition problem open.

## Result

**The cycle test fails.** [Theorem separation](../formal/FrontierResearch/Guarded/Separation.lean) proves both unsafety and the absence of reachable cycles for exactly the same three equations. All variables and derivations are quantified. The proof does not need the earlier six-atom example. The distinction between q and r is essential to the proof. The extra reverse inclusion makes the standard self-loop typable by [reverse_control](../formal/FrontierResearch/Guarded/Theory.lean).

## Checks and limits

Lean 4.33.1. In `formal` run `lake build FrontierResearch.Guarded.Separation` and `lake env leanchecker --fresh FrontierResearch.Guarded.Separation`. The proof of separation uses propext and Quot.sound. The infinite path itself is axiom-free. No search bound or external theorem about divergence is used.

The example has a finite growth witness. A term returns as a subterm of its own proper reduct. If the same property held for some typable subject in every unsafe theory it would imply a positive answer to [issue 52](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/52). This has not been proved. Tests of more general failures must still allow reductions below binders and erasure of unused arguments.
