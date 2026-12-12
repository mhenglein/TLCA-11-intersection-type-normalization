# Candidate necessity · inconclusive

[Q004](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/4) · 12 December 2026. Attempt to recover an exact model by taking the terms typable at each fixed type in one universal context.

This interpretation need not give our [candidate arrow](../formal/FrontierResearch/Candidates.lean), even without equations. Suppose f has the sole declaration (A → C) ∩ (B → D), with four distinct atoms. For every argument typable at A ∩ B, the application has type C ∩ D by two projections and a pairing. There is no derivation of f at (A ∩ B) → (C ∩ D). The outer arrow components available for f are confined to the original two. This follows by induction over the variable and intersection rules. Renaming arbitrary variables in a fixed context is also problematic.

This rules out the naive construction. It does **not** refute necessity of a different candidate model. Cousineau's [Theorem 4.14](https://lmcs.episciences.org/845/pdf#page=22) gives a complete strengthened candidate semantics for minimal deduction modulo with implication and universal quantification. It does not give the same-subject intersection rule here.

[The table approach](../research/claims/C002.md) keeps the set of all typings and avoids that arrow equation. The next question for this route is whether simultaneous closure can give actual candidate equalities, a stronger result than table simulation.
