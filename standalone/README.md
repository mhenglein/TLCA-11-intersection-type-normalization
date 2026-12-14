# Checking complexity, recognition and candidate models

With Lean 4.33.1 installed, run this command from the repository root.

```sh
./standalone/check-reduction.sh
```

The [script](check-reduction.sh) needs Bash, standard shell utilities and the pinned Lean toolchain. It builds 150 source modules in a temporary directory without Lake or mathlib. It checks 343 exact axiom reports and runs `leanchecker --fresh ReductionAudit`. The [completeness theorem](../formal/FrontierResearch/Total/Completeness.lean) proves the exact degree for arbitrary finite lists. The [review](../reviews/2026-12-13-complexity.md) explains the two arithmetic conventions and the ordinary computability step.

For [one equation](../formal/FrontierResearch/OneEquation/Conflict.lean) the same script checks the negative answer on promised inputs and [the exact degree](../formal/FrontierResearch/OneEquation/Degree.lean). See [the review](../reviews/2026-12-13-single.md).

For [candidate necessity](../research/questions/Q004.md) this also checks [ShapeTest.separation](../formal/FrontierResearch/ShapeTest/Separation.lean) and its controls. The [original 29 statements](../reviews/2026-12-13-models.md) and the eleven in [Short](../formal/FrontierResearch/ShapeTest/Short.lean) use at most `propext` and `Quot.sound`. The [focused check](../README.md#verify) needs only eight project modules.

The [earlier singleton proof](../formal/FrontierResearch/Counter/Diagonal.lean) rules out recognition of safety. The [list proof](../formal/FrontierResearch/SNDiag/Conflict.lean) rules out recognition of unsafety. Both use the explicit register model. See the [review](../reviews/2026-12-13-recognition.md) for the scope. The [earlier SSTS01 route](../formal/FrontierResearch/SSTS/Reduction.lean) is independent of both proofs. See the [decision review](../reviews/2026-12-13-register.md) and the [singleton cycle separation](../reviews/2026-12-13-cycles.md). The same command checks [returns to instances](../reviews/2026-12-13-loops.md), [identity demands](../reviews/2026-12-13-identity.md), [a safe application](../reviews/2026-12-13-sprobe.md) and [the general tree theorem](../reviews/2026-12-13-columns.md).

For a smaller source checkout, these two paths suffice.

```sh
dest="$(mktemp -d)"
git archive HEAD standalone formal/FrontierResearch | tar -x -C "$dest"
"$dest/standalone/check-reduction.sh"
```

# One redex is enough

From the repository root with Lean 4.33.1 installed, run

```sh
./standalone/check.sh
```

The script uses the [toolchain pin](lean-toolchain), Bash and standard shell utilities. If you use elan, install the pinned toolchain once with `elan toolchain install v4.33.1`. The check itself needs only this directory and an installed toolchain. It needs no Lake project, Python, mathlib or compiled files from this repository.

## What to read

1. [Terms](OneRedex/Terms.lean) defines raw lambda terms, capture-free substitution, full beta reduction and strong normalization by accessibility. [Rules](OneRedex/Rules.lean) defines the calculus, congruence, finite contexts and their equivalence to total environments.
2. [Guard](OneRedex/Guard.lean) defines the function computed from M. `make_probe` proves closedness, normality, typing, the three contractions to I, and reflection of strong normalization. `three_iff` proves the elementary equivalence. These three source files suffice for this argument.
3. [Optimal](OneRedex/Optimal.lean) imports only Terms. If F is normal and F I reaches any normal form in at most two steps, then every reduction terminates.
4. [Controls](OneRedex/Controls.lean) types a literal loop. [OneRedex](OneRedex.lean) gives the finite-context statement and combines the results. `sharp_probe` transforms every counterexample. `sharp_example` and `two_example` show that the hypotheses occur in practice.

5. [Certificates](OneRedex/Certificates.lean), [Depth](OneRedex/Depth.lean) and [Effective](OneRedex/Effective.lean) give the [packet theorem](../research/claims/C008.md) for the decision question. These modules also check malformed proofs and a loop.

The [checker](check.sh) copies only Lean sources into a fresh directory, compiles with warnings as errors, verifies the 15 [axiom reports](Audit.lean), then runs `leanchecker --fresh Audit`. The lower bound and the two-step control use no axioms. Three new checks use only `propext`. The remaining ten use exactly `propext` and `Quot.sound`. Only the full library proves the type-table criterion, its limits and the signed sufficient pattern. [Full verification guide](../formal/README.md).

To repeat the isolation test from the repository root with a committed checkout, run

```sh
dest="$(mktemp -d)"
git archive HEAD standalone | tar -x -C "$dest"
"$dest/standalone/check.sh"
```

The [Lake configuration](../formal/lakefile.toml) imports these same files. Edit them here. There is no generated copy to synchronize.
