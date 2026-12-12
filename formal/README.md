# Lean verification

From the root use `python3.12 scripts/check_formal.py`. The script builds the library, checks the exact axioms of the [listed declarations](audit.json) against [Lean's reports](AxiomAudit.lean), then replays their import closure with `lake env leanchecker --fresh AxiomAudit`. The pin is [Lean 4.33.1](lean-toolchain). There are no third-party Lean dependencies. To inspect the theorem types directly, run `lake build && lake env lean AxiomAudit.lean` here.

| Read in this order | What to check |
| --- | --- |
| [Terms](FrontierResearch/Terms.lean) | Raw lambda terms, de Bruijn indices, substitution, all four one-step rules and accessibility. |
| [Rules](FrontierResearch/Rules.lean) | Fixed equations, congruence, seven rules, total environments and the equivalent finite statement. |
| [Candidates](FrontierResearch/Candidates.lean) | Closure, beta expansion, universal quantification over renamings. |
| [Sound](FrontierResearch/Sound.lean) | Arbitrary model implies strong normalization. This is a one-way theorem. |
| [Example](FrontierResearch/Example.lean) | Least pair, comparison with its swap, redundant conjunct, two exact equations. |
| [Controls](FrontierResearch/Controls.lean) | A literal self-step, its typing and failure of accessibility. |
| [Contexts](FrontierResearch/Contexts.lean) | Strengthening, inverse substitution, head expansion with a typed argument. |
| [Tables](FrontierResearch/Tables.lean) | Type operations and their exact correspondence with derivations. |
| [Complete](FrontierResearch/Complete.lean) | Ordinary typability iff strong normalization. |
| [Simulation](FrontierResearch/Simulation.lean) | A relation on the two type algebras characterizes safety in both directions. |

The proof checker validates formal declarations. Compare them separately with [the source question](../research/problem.md).
