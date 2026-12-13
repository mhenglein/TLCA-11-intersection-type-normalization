# Lean verification

For the decision reduction use `./standalone/check-reduction.sh` at the root. For Theorem 1 alone, [run the standalone proof](../standalone/README.md). For the full development, from the root use `python3.12 scripts/check_formal.py`. The script builds the library, checks the exact axioms of the [listed declarations](audit.json) against [Lean's reports](AxiomAudit.lean), then replays their import closure with `lake env leanchecker --fresh AxiomAudit`. The pin is [Lean 4.33.1](lean-toolchain). There are no third-party Lean dependencies. To inspect the theorem types directly, run `lake build && lake env lean AxiomAudit.lean` here.

| Read in this order | What to check |
| --- | --- |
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
| [Identity](FrontierResearch/Identity.lean) | Theorem 2 combines the standalone construction and the table criterion. |
| [Balanced](FrontierResearch/Balanced.lean) | Literal self-loop despite invariant signed counts, sizes and leaf order. |
| [Signed](FrontierResearch/Signed.lean) | Least fixed point, swap, redundant conjunct and sufficient pattern on lists of expressions. |
| [Witness](FrontierResearch/Witness.lean) | Inhabited tests on both sides, including a weakly normalizing expression that fails strong normalization. |
| [Scope](FrontierResearch/Scope.lean) | The ordinary match on a single tree can encode any raw normalization question. |
| [Certificates](../standalone/OneRedex/Certificates.lean) | Exact checks for equality and typing. |
| [Depth](../standalone/OneRedex/Depth.lean) | All beta successors and finite bounds. |
| [Effective](../standalone/OneRedex/Effective.lean) | Packet theorem and executable controls. |

The [clean receipt](../results/reduction-check.json) records the infrastructure and formal checks at the proof revision. The [inventory](audit.json) lists 72 declarations. Their only reported axioms are `propext`, `Classical.choice` and `Quot.sound`, with smaller sets for some. The template's top-level `INFRASTRUCTURE_ONLY` label reflects the absence of registered numerical experiments. Read the separate `formal` field for the kernel replay.

The [dependency comparison](../reviews/2026-12-12-sharpness-and-scope.md) counts lines in each import closure, including the source defining the theorem. The proof checker validates formal declarations. Compare them separately with [the source question](../research/problem.md).
