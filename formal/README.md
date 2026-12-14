# Lean verification

For the exact complexity, recognition and candidate results use `./standalone/check-reduction.sh` at the root. For the sharp-witness theorem alone, [run the standalone proof](../standalone/README.md). For the full development, from the root use `python3.12 scripts/check_formal.py`. The script builds the library, checks the exact axioms of the [listed declarations](audit.json) against [Lean's reports](AxiomAudit.lean), then replays their import closure with `lake env leanchecker --fresh AxiomAudit`. The pin is [Lean 4.33.1](lean-toolchain). There are no third-party Lean dependencies. To inspect the theorem types directly, run `lake build && lake env lean AxiomAudit.lean` here.

| Read in this order | What to check |
| --- | --- |
| [Term inclusion](FrontierResearch/Complete.lean) and [exact test](FrontierResearch/Identity.lean) | [C027](../research/claims/C027.md) compares the same term. [C004](../research/claims/C004.md) compares the same type-table construction. |
| [Equation](FrontierResearch/ShapeTest/Equation.lean) and [Short](FrontierResearch/ShapeTest/Short.lean) | [C031](../research/claims/C031.md) excludes every exact candidate model. [C032](../research/claims/C032.md) proves the singleton safe. Start with [`probe`](FrontierResearch/ShapeTest/Short.lean#L67), then [`interpret`](FrontierResearch/ShapeTest/Short.lean#L104) and [the three conclusions](FrontierResearch/ShapeTest/Short.lean#L142). [Check these modules alone](../README.md#verify). |
| [Original argument](FrontierResearch/ShapeTest/Separation.lean) | The marked-variable proof in [§7](../output/pdf/tlca11.pdf#page=11) also checks the open call and excludes the identity. See [its review](../reviews/2026-12-13-models.md). |
| [One equation](FrontierResearch/OneEquation/Conflict.lean), [tree](FrontierResearch/OneEquation/Tree.lean) and [all calls](FrontierResearch/OneEquation/Degree.lean) | [C028](../research/claims/C028.md) gives a typed expansion. [C029](../research/claims/C029.md) excludes a recognizer even with a promise. [C030](../research/claims/C030.md) gives the full degree and excludes invalid codes from the language. |
| [Completeness](FrontierResearch/Total/Completeness.lean), [two conventions](FrontierResearch/Total/Matrix.lean) and [reduction](FrontierResearch/Total/Hardness.lean) | [C026](../research/claims/C026.md) proves membership and hardness by primitive recursive maps. Read [the ordinary computability step](../sources/README.md#exact-degree-for-finite-lists) separately. |
| [Numerical checker](FrontierResearch/Numerical/Horn.lean), [rules](FrontierResearch/Numerical/Rules.lean), [inclusion](FrontierResearch/Numerical/Upper.lean) and [controls](FrontierResearch/Numerical/Controls.lean) | [C025](../research/claims/C025.md) compares proofs of the same subject and rejects numbers outside the list encoding. |
| [Construction](FrontierResearch/Total/Syntax.lean), [calls](FrontierResearch/Total/Calls.lean), [collection](FrontierResearch/Fan/Requests.lean), [all typings](FrontierResearch/Fan/Safety.lean) and [examples](FrontierResearch/Total/Examples.lean) | [C024](../research/claims/C024.md) uses the same equations for every numerical argument. |
| [Failure recognition](FrontierResearch/SNDiag/Conflict.lean), [exact inputs](FrontierResearch/Suffix/Code.lean) and [precomposition](FrontierResearch/Counter/BlocksExit.lean) | [C022](../research/claims/C022.md) proves no register program accepts exactly the unsafe inputs. |
| [Choice codes](FrontierResearch/Choices/Test.lean), [iteration](FrontierResearch/SNDiag/Primitive.lean), [search](FrontierResearch/SNDiag/Accept.lean) and [translation](FrontierResearch/Bracket/Transfer.lean) | A closed term strongly normalizes exactly on acceptance. [C021](../research/claims/C021.md) transfers this to the actual paired equations. |
| [Diagonal](FrontierResearch/Counter/Diagonal.lean) and [Machine](FrontierResearch/Counter/Machine.lean) | [C012](../research/claims/C012.md) rules out a finite register program accepting exactly safe singleton inputs. |
| [Table](FrontierResearch/Counter/Table.lean), [Equivalence](FrontierResearch/Counter/Equivalence.lean) and [Controls](FrontierResearch/Counter/Controls.lean) | [C011](../research/claims/C011.md) compiles runs into shared traces and recovers a run from any successful trace. |
| [Compile](FrontierResearch/Counter/Compile.lean) and [TypeCode](FrontierResearch/Counter/TypeCode.lean) | Numerical effectivity and injectivity of the actual ordered input syntax. |
| [Blocks](FrontierResearch/Counter/Blocks.lean), [iteration](FrontierResearch/Counter/BlocksExpr.lean) and [handoff](FrontierResearch/Counter/BlocksExit.lean) | Preprocessing for arbitrary finite register continuations. |
| [Inverse](FrontierResearch/Degree/Inverse.lean), [Check](FrontierResearch/Degree/Check.lean) and [Boundary](FrontierResearch/Degree/Boundary.lean) | [C013](../research/claims/C013.md) checks the data-level upper test and hardness map. The hierarchy interpretation is on paper. |
| [Identity](FrontierResearch/Copy/Identity.lean), [Tests](FrontierResearch/Uniform/Tests.lean) and [Controls](FrontierResearch/Uniform/Controls.lean) | [C017](../research/claims/C017.md) and [C018](../research/claims/C018.md) test one discarded argument and prove safety for the general identity family. |
| [Source](FrontierResearch/SProbe/Source.lean), [Target](FrontierResearch/SProbe/Target.lean) and [Tree](FrontierResearch/SProbe/Tree.lean) | [C019](../research/claims/C019.md) rules out unrestricted input marks for S and verifies safety for the two-leaf example. |
| [Columns](FrontierResearch/Cube/Tests.lean), [typing](FrontierResearch/Cube/Sound.lean), [printer](FrontierResearch/Cube/Tree.lean), [equivalence](FrontierResearch/Cube/Safety.lean) and [controls](FrontierResearch/Cube/Controls.lean) | [C020](../research/claims/C020.md) proves the S,K tree equivalence for every term, context and type on the safety side. |
| [Checker](FrontierResearch/Loops/Check.lean), [soundness](FrontierResearch/Loops/Sound.lean) and [example](FrontierResearch/Drift/Example.lean) | [C016](../research/claims/C016.md) checks returns to substitution instances and separates a subject from its theory. |
| [Guarded](FrontierResearch/Guarded/Singleton.lean), [Layers](FrontierResearch/Guarded/Layers.lean) and [Separation](FrontierResearch/Guarded/Separation.lean) | [C015](../research/claims/C015.md) excludes every reachable cycle for an unsafe singleton. |
| [TraceCycle](FrontierResearch/Period/TraceCycle.lean) and [Growing](FrontierResearch/Period/Growing.lean) | [C014](../research/claims/C014.md) separates a cycle in one typable witness from repetition below a particular term. |
| [Source](FrontierResearch/SSTS/Source.lean) and [Reduction](FrontierResearch/SSTS/Reduction.lean) | Start here for [C010](../research/claims/C010.md). The rule list alone determines one equation. |
| [Columns](FrontierResearch/SSTS/Columns.lean), [Word](FrontierResearch/SSTS/Word.lean), [Decode](FrontierResearch/SSTS/Decode.lean), [Growth](FrontierResearch/SSTS/Growth.lean) | Initial width, edge invariant, guard, encoding and decoding. [Four controls](FrontierResearch/SSTS/Controls.lean). |
| [Trace](FrontierResearch/Trace/Tables.lean) and [Run](FrontierResearch/Trace/Run.lean) | One shared program gives a typed loop. |
| [Real](FrontierResearch/Marker/Real.lean), [World](FrontierResearch/Marker/World.lean), [Sound](FrontierResearch/Marker/Sound.lean), [Transfer](FrontierResearch/Marker/Transfer.lean) | Open terms, renamings, substitution, pointwise interpretation of U. |
| [Trees](FrontierResearch/Probe/Trees.lean), [Slots](FrontierResearch/Probe/Slots.lean), [Invert](FrontierResearch/Extract/Invert.lean), [Program](FrontierResearch/Extract/Program.lean), [Equivalence](FrontierResearch/Extract/Equivalence.lean) | [C009](../research/claims/C009.md) extracts a common program or validates the full equation. |
| [Terms](../standalone/OneRedex/Terms.lean) | Raw lambda terms, de Bruijn indices, substitution, all four one-step rules and accessibility. |
| [Rules](../standalone/OneRedex/Rules.lean) | Fixed equations, congruence, seven rules, total environments and the equivalent finite statement. |
| [Guard](../standalone/OneRedex/Guard.lean) | One declaration for z, syntax-only map, typing, recovery and three contractions. |
| [Optimal](../standalone/OneRedex/Optimal.lean) | Two steps to any normal form force strong normalization. |
| [OneRedex](../standalone/OneRedex.lean) | Finite contexts, sharpness for every failure and inhabited cases. |
| [Boundary](FrontierResearch/Boundary.lean) | Two-step counterexamples if F need not be normal or if I changes. |
| [Candidates](FrontierResearch/Candidates.lean) | Closure, beta expansion, universal quantification over renamings. |
| [Sound](FrontierResearch/Sound.lean) | Arbitrary model implies strong normalization. This is a one-way theorem. |
| [Example](FrontierResearch/Example.lean) | One signed expression generates both printed equations by definitional equality. |
| [Controls](../standalone/OneRedex/Controls.lean) | A literal self-step, its typing and failure of accessibility. |
| [Contexts](FrontierResearch/Contexts.lean) | Strengthening, inverse substitution, head expansion with a typed argument. |
| [Tables](FrontierResearch/Tables.lean) | Type operations and their exact correspondence with derivations. |
| [Complete](FrontierResearch/Complete.lean) | Ordinary typability iff strong normalization. |
| [Simulation](FrontierResearch/Simulation.lean) | A relation on the two type algebras characterizes safety in both directions. |
| [Basis](FrontierResearch/Basis.lean) | One family of head and full tables for all E. Realization in both directions and nonempty ordinary results. |
| [Identity](FrontierResearch/Identity.lean) | The criterion combines the standalone construction and the table criterion. |
| [Balanced](FrontierResearch/Balanced.lean) | Literal self-loop despite invariant signed counts, sizes and leaf order. |
| [Signed](FrontierResearch/Signed.lean) | Least fixed point, swap, redundant conjunct and sufficient pattern on lists of expressions. |
| [Witness](FrontierResearch/Witness.lean) | Inhabited tests on both sides, including a weakly normalizing expression that fails strong normalization. |
| [Scope](FrontierResearch/Scope.lean) | The ordinary match on a single tree can encode any raw normalization question. |
| [Certificates](../standalone/OneRedex/Certificates.lean) | Exact checks for equality and typing. |
| [Depth](../standalone/OneRedex/Depth.lean) | All beta successors and finite bounds. |
| [Effective](../standalone/OneRedex/Effective.lean) | Packet theorem and executable controls. |

The [earlier proof receipt](../results/models-check.json) covers the 391 declarations in the published edition. The [current audit](../results/2026-12-14-short.json) covers all 402 [listed declarations](audit.json), including eleven for the [short proof](../reviews/2026-12-14-short.md). Their only reported axioms are `propext`, `Classical.choice` and `Quot.sound`, with smaller sets for some. The template's top-level `INFRASTRUCTURE_ONLY` label reflects the absence of registered numerical experiments. Read the separate `formal` field for the kernel replay.

The [dependency comparison](../reviews/2026-12-12-sharpness-and-scope.md) counts lines in each import closure, including the source defining the theorem. The proof checker validates formal declarations. Compare them separately with [the source question](../research/problem.md).

## Browse and maintain the proof index

[Search the published statements](https://mhenglein.github.io/TLCA-11-intersection-type-normalization/proofs.html) or read the [generated statements](../docs/lean.json). Each record names its source file and location. The audit inventory owns the expected axiom sets and the `standalone` flag. From the root, regenerate the full audit and the marked shell block with `python3.12 scripts/generate_audits.py --write`. Run `python3.12 scripts/check.py` to catch drift. The standalone script needs no Python.

After building the library, run these commands in `formal/` to regenerate and compare the index without network access.

```sh
mkdir -p ../work
lake env lean ../scripts/Export.lean > ../work/lean.json
cmp ../docs/lean.json ../work/lean.json
```
