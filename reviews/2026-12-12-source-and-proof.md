# Independent checks against the source

12 December 2026 · [Problem PDF](https://tlca.di.unito.it/opltlca/problem11.pdf) · [HTML](https://tlca.di.unito.it/opltlca/opltlcasu18.html) · [Proof revision e9bc59c4b](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/formal)

Two AI reviewers started in separate contexts without the proof-development conversation. Each was asked to read the original question first. This record summarizes their reports and the integrator's responses. These are internal independent checks. There has been no external peer review or ruling by the problem list.

## Finding and scope

Both reviewers found an exact necessary-and-sufficient condition for the [specified calculus](../research/problem.md). The source gives the conversion rule and finite equations explicitly. It leaves the base intersection assignment system implicit. We use Curry-style D with binary intersection on the same subject, fixed atoms, no top, no extra subtyping, and reduction in every term position. David and Nour [§6, item 1](https://arxiv.org/pdf/0905.1032#page=13) explicitly discuss this example in D. Results for other base systems need separate arguments.

The main condition quantifies over an infinite family. Its construction still reflects normal-form syntax and allows unbounded type witnesses. Neither review found a decision procedure, a necessary finite syntactic criterion, or evidence of undecidability. Both readers considered the restriction to one normal form and one fixed argument to be proved for arbitrary inputs. They recommended reporting the result as a semantic characterization. We have done so.

## Reader 1 · source and mathematical argument

The first reader checked [the simulation revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/b8f1a2fa2251329f580a90b0fe5193bbfb67e1ed/formal), the ordinary explanations of C001 and C002, and the added basis and balanced modules. They also spot-checked the identity argument during development. This was a read-only review without a build.

- C001. The least mixed fixed point, swap argument and absorption prove both literal equations. Adequacy gives a sufficient model criterion. The example was already known. We credit the 2009 report.
- C002. The table operations match derivations. The safe-to-simulation witness uses the tables of all terms, so that theorem alone is close to a semantic restatement. The ordinary match may use completely different types and context.
- C003. The balanced example refutes the specified additive invariants as a safety test. It does not exclude all possible polarity conditions.
- C004. Generating heads and full tables restricts the comparison to normal forms. The important extra step is recovering any original computation from one identity application. The reader requested an explicit check of that final proof and updates to stale status text. Reader 2 and the clean replay below cover it. C002, STATE and the Lean guide now describe the restriction.

## Reader 2 · pinned final proof and independent build

The second reader copied [e9bc59c4b4ad99f97d7eb86a13885625beb93dfc](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc) into a separate scratch checkout. They reported passing all 35 tests with `python3.12 scripts/check.py` and a passing formal check with Lean 4.33.1, 28 audited declarations and kernel replay. The review covered the source definitions, both directions of the final equivalence, witnesses and signed generalization.

- [Terms and Rules](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/formal/FrontierResearch) include reductions under lambdas and both application children. `finite_iff` checks the move between a total assignment and a finite list with an unused default.
- [Tables and Basis](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/formal/FrontierResearch) implement closure on the same subject. A product requires a common context. `Basis.realize` and `basis_of_normal` cover both directions. The head restriction excludes lambda heads.
- [Identity](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/formal/FrontierResearch/Identity.lean) closes open terms, fixes the output type, delays every application, then reflects strong normalization back to the original subject. The three-step path is a witness property. It is no bound on all reduction paths.
- [Witness](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/formal/FrontierResearch/Witness.lean) checks a failure even under the restricted hypotheses. [Signed](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/formal/FrontierResearch/Signed.lean) proves C005 by a mixed order, swap and the two bounds on the unsplit expression. `printed_instance` is definitional. The theorem is sufficient on its generated family.

## Integrator checks

The [clean reproduction receipt](../results/proof-check.json) pins the proof sources. All 35 infrastructure tests and the formal check passed. No experiments are registered. The template's experiment status is `NOT_RUN`. The kernel checked the compiled audit import closure with `leanchecker --fresh`. Only `propext` and `Quot.sound` appear across the listed declarations. The final paper was checked separately by the integrator for text, page layout, reproducible bytes and links to this proof revision. The independent reviews cover the mathematics and Lean files, not the paper layout.
