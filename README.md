# TLCA 11 · Equations on intersection types and strong normalization

[Read the paper](output/pdf/tlca11-safety.pdf) · [Run the standalone proof](standalone/README.md) · [Full Lean proof](formal/README.md) · [Original question](https://tlca.di.unito.it/opltlca/problem11.pdf)

**Safety is Π⁰₂-complete.** Deciding whether a finite list of type equations is safe is as hard as deciding whether a program halts on every input. Safety means every reduction of every typable term ends. We use [Curry-style system D](research/problem.md) for [TLCA problem 11](https://tlca.di.unito.it/opltlca/problem11.pdf).

[Read the four-page argument](output/pdf/tlca11-safety.pdf#page=35) · [Lean theorem](formal/FrontierResearch/Total/Completeness.lean) · [Issue 87](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/87) · [Review](reviews/2026-12-13-complexity.md) · [Clean receipt](results/complexity-check.json)

The [original question](research/problem.md) asks which equations preserve termination. [An exact condition](research/claims/C004.md) answers that question through infinitely many tests. To see the upper bound, take each valid typing under the equations and ask for an ordinary typing of the same term.

For the matching lower bound, [one fixed list](research/claims/C024.md) tests every input of a program. To test input 2, compose the program twice with the successor operation and apply it to zero. The [worked example](formal/FrontierResearch/Total/Examples.lean) succeeds on 0 and 1 and fails only on 2. This single failure makes the list unsafe. When every input succeeds, the proof covers **all** typable terms.

## What an algorithm can recognize

No program recognizes exactly the safe finite lists. No program recognizes exactly the unsafe ones either. A recognizer may run forever on negative inputs.

For example, take a program that needs two decrements to reach its accepting state. With one unit it gets stuck. With two it accepts. We can turn these same two runs into equations in two ways.

| Construction | Input 1 | Input 2 | What follows |
| --- | --- | --- | --- |
| [One equation checking an accepting run](research/claims/C011.md) | Safe | Unsafe | [No recognizer of safety, even on singletons](research/claims/C012.md) |
| [A list checking a search for a run](research/claims/C022.md) | Unsafe | Safe | [No recognizer of unsafety on arbitrary lists](formal/FrontierResearch/SNDiag/Conflict.lean) |

In the second construction a lambda term searches for a finite accepting run. If it finds one, every reduction terminates. The [tree theorem](research/claims/C020.md) ensures every other term typable under the same list also terminates. Without a run, the search itself diverges. A proposed recognizer could then be made to accept an input exactly when it does not accept that input. Start at [page 27 of the paper](output/pdf/tlca11-safety.pdf#page=27) for this argument.

[A single equation](research/claims/C015.md) already defeats every test based on reaching a finite cycle. [A stronger test](research/claims/C016.md) catches this example by allowing a substitution instance inside a larger term. [It too must miss some unsafe lists](research/claims/C023.md).

**Open question.** Can a program [recognize unsafe singletons](research/questions/Q021.md)? One [restricted family](research/claims/C013.md) has a complete Π⁰₁ safety problem.

[Issue 7](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7) · [Issue 52](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/52) · [Decision review](reviews/2026-12-13-register.md) · [Tree review](reviews/2026-12-13-columns.md) · [Recognition review](reviews/2026-12-13-recognition.md) · [Recognition receipt](results/recognition-check.json)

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

Build a type table for a closed normal function twice using **one construction**, once with E and once without equations. Whenever the first gives the function the prescribed input and result, the second must accept the identity at some types. [The exact criterion](research/claims/C004.md) proves that this holds exactly when every E-typable term strongly normalizes.

The tables still encode normal forms. [Even one match](research/claims/C007.md) can encode strong normalization of an arbitrary lambda term. That result holds at a fixed E. The [decision proof](research/claims/C012.md) varies E. We make no claim about priority or acceptance by the TLCA list.

| Result | Argument | Lean |
| --- | --- | --- |
| Safety is Π⁰₂-complete | [Exact degree](research/claims/C026.md) | [pi_two_complete and register_complete](formal/FrontierResearch/Total/Completeness.lean) |
| Safe list codes have a primitive recursive test under ∀∃ | [Two proofs](research/claims/C025.md) | [upper](formal/FrontierResearch/Numerical/Upper.lean) |
| One fixed list tests all numerical inputs | [Repeated composition](research/claims/C024.md) | [all_iff](formal/FrontierResearch/Total/Hardness.lean) |
| Unsafety cannot be recognized in general | [Search and diagonal](research/claims/C022.md) | [no_unsafe_recognizer](formal/FrontierResearch/SNDiag/Conflict.lean) |
| Closed terms to paired equations | [Bracket abstraction](research/claims/C021.md) | [reduction](formal/FrontierResearch/Bracket/Transfer.lean) |
| Safety cannot be recognized on singletons | [Direct diagonal](research/claims/C012.md) | [no_singleton_recognizer](formal/FrontierResearch/Counter/Diagonal.lean) |
| Register simulation | [Control, guard and units](research/claims/C011.md) | [safe_iff](formal/FrontierResearch/Counter/Equivalence.lean) |
| Exact degree of the covered family | [Recover a table](research/claims/C013.md) | [universal and hard](formal/FrontierResearch/Degree/Boundary.lean) |
| A loop in a discarded call | [One and two demands](research/claims/C017.md) | [separation](formal/FrontierResearch/Copy/Identity.lean) |
| A safe family with arbitrary identity demands | [Two distinct atoms](research/claims/C018.md) | [safe](formal/FrontierResearch/Uniform/Tests.lean) · [exact_pair](formal/FrontierResearch/Uniform/Controls.lean) |
| A safe application where the same tests fail | [Three equations for S S](research/claims/C019.md) | [obstruction](formal/FrontierResearch/SProbe/Target.lean) · [separation](formal/FrontierResearch/SProbe/Tree.lean) |
| Safety exactly matches normalization of a printed S,K tree | [Paired equations](research/claims/C020.md) | [Tree.safe_iff](formal/FrontierResearch/Cube/Safety.lean) · [controls](formal/FrontierResearch/Cube/Controls.lean) |
| A finite test for growing terms | [Returns and changing arguments](research/claims/C016.md) | [certificate_iff](formal/FrontierResearch/Loops/Check.lean) |
| One unsafe equation without any reachable cycle | [Two tests for head termination](research/claims/C015.md) | [singleton_separation](formal/FrontierResearch/Guarded/Singleton.lean) |
| Cycle witnesses and their limits | [Divergence without repetition](research/claims/C014.md) | [Covered](formal/FrontierResearch/Period/TraceCycle.lean) and [growing](formal/FrontierResearch/Period/Growing.lean) |
| Earlier proof from rewriting | [SSTS01 reduction](research/claims/C010.md) | [reduction and reverse_correct](formal/FrontierResearch/SSTS/Reduction.lean) |
| Covered table equivalence | [Shared program](research/claims/C009.md) | [safe_iff_no_program](formal/FrontierResearch/Extract/Equivalence.lean) |
| Effective upper bound for the decision question | [Certificates and depth](research/claims/C008.md) | [finite_test_iff](standalone/OneRedex/Effective.lean) |
| Sharp reduction to a single call | [Three steps](research/claims/C006.md) | [finite_three_iff and sharp_probe](standalone/OneRedex.lean) |
| Exact condition on E | [Synchronized tables](research/claims/C004.md) | [tlca11](formal/FrontierResearch/Identity.lean) |
| What one match can encode | [Limit and counterexample](research/claims/C007.md) | [individual_test](formal/FrontierResearch/Scope.lean) |
| Alternative characterization | [Simulation](research/claims/C002.md) | [simulation_iff](formal/FrontierResearch/Simulation.lean) |
| The two equations on the sheet are safe | [Why the extra arrow is harmless](research/claims/C001.md) | [printed_safe](formal/FrontierResearch/Example.lean) |
| A sufficient pattern for finite systems | [Signed pairs](research/claims/C005.md) | [signed_safe](formal/FrontierResearch/Signed.lean) |
| A size-preserving equation can type a loop | [Counterexample](research/claims/C003.md) | [Checked witnesses](formal/FrontierResearch/Witness.lean) |

David and Nour already reported the printed example as strongly normalizing in [§6, item 1 of their preprint](https://arxiv.org/pdf/0905.1032#page=13). The [source guide](sources/README.md) distinguishes the general question from related results on subtyping and head normalization.

## Verify and contribute

With [Lean 4.33.1](standalone/lean-toolchain) installed, check the complexity and recognition proofs from the root.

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

[One-redex proof receipt](results/sharp-check.json) · [Independent checks](reviews/2026-12-12-sharpness-and-scope.md) · [Rebuild the paper](paper/README.md) · [Research state](STATE.md) · [Index](research/INDEX.md) · [Issues](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues) · [Contributing](CONTRIBUTING.md)

AI-assisted research and formalization using the [frontier research template](https://github.com/mhenglein/frontier-research-template). Cite the exact revision and original sources.
