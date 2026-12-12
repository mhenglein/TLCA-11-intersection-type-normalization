# Lean verification

From the root use `python3.12 scripts/check_formal.py`. The script builds the library, checks the exact axioms of the [listed declarations](audit.json) against [Lean's reports](AxiomAudit.lean), then replays their import closure with `lake env leanchecker --fresh AxiomAudit`. The pin is [Lean 4.33.1](lean-toolchain). There are no third-party Lean dependencies. To inspect the theorem types directly, run `lake build && lake env lean AxiomAudit.lean` here.

| Read in this order | What to check |
| --- | --- |
| [Terms](../standalone/OneRedex/Terms.lean) | Raw lambda terms, de Bruijn indices, substitution, all four one-step rules and accessibility. |
| [Rules](../standalone/OneRedex/Rules.lean) | Fixed equations, congruence, seven rules, total environments and the equivalent finite statement. |
| [Candidates](FrontierResearch/Candidates.lean) | Closure, beta expansion, universal quantification over renamings. |
| [Sound](FrontierResearch/Sound.lean) | Arbitrary model implies strong normalization. This is a one-way theorem. |
| [Example](FrontierResearch/Example.lean) | Least pair, comparison with its swap, redundant conjunct, two exact equations. |
| [Controls](../standalone/OneRedex/Controls.lean) | A literal self-step, its typing and failure of accessibility. |
| [Contexts](FrontierResearch/Contexts.lean) | Strengthening, inverse substitution, head expansion with a typed argument. |
| [Tables](FrontierResearch/Tables.lean) | Type operations and their exact correspondence with derivations. |
| [Complete](FrontierResearch/Complete.lean) | Ordinary typability iff strong normalization. |
| [Simulation](FrontierResearch/Simulation.lean) | A relation on the two type algebras characterizes safety in both directions. |
| [Basis](FrontierResearch/Basis.lean) | One family of head and full tables for all E. Realization in both directions and nonempty ordinary results. |
| [Identity](FrontierResearch/Identity.lean) | The closed normal form, fixed output, identity argument, three-step path and main equivalence. |
| [Balanced](FrontierResearch/Balanced.lean) | Literal self-loop despite invariant signed counts, sizes and leaf order. |
| [Signed](FrontierResearch/Signed.lean) | Sufficient pattern on arbitrary lists of expressions. |
| [Witness](FrontierResearch/Witness.lean) | Inhabited tests on both sides, including a weakly normalizing expression that fails strong normalization. |

The [clean receipt](../results/proof-check.json) records the infrastructure and formal checks at the proof revision. The [inventory](audit.json) lists 28 declarations. Their only reported axioms are `propext` and `Quot.sound`, with smaller sets for some. The template's top-level `INFRASTRUCTURE_ONLY` label reflects the absence of registered numerical experiments. Read the separate `formal` field for the kernel replay.

The proof checker validates formal declarations. Compare them separately with [the source question](../research/problem.md).
