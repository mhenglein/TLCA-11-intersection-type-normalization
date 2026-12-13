# Two failed shortcuts for the decision question

13 December 2026 · Codex p11-invariant and p11-reduction · base d09225707a69228f25ed2ee030f093edce97fa4d · [A004](../research/approaches/A004.md)

## Can equations be checked independently?

[Issue 18](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/18). Use the sides L,R of [C003](../research/claims/C003.md) on a,b. Add distinct fresh atoms p,q. The list p=L, q=R is safe. Interpret a,b by the candidate of all strongly normalizing terms and p,q by the respective denotations of L,R. The same interpretation of the original atoms works for any subset of those definitions. The separate equation p=q is safe by assigning both the same candidate. Their union entails L=R by symmetry and transitivity. Reuse the typing of the self-loop in C003. So even a safe pair of definitions plus a safe atom equality can be unsafe.

This rules out conjunction of independent verdicts. Assigning every atom the same top candidate proves every arrow-free theory safe by idempotence of intersection. That restricted test misses the [signed examples](../research/claims/C005.md) with arrows. The balanced equation defeats signed counts even when every class is finite. These are paper arguments using [model soundness](../formal/FrontierResearch/Sound.lean), without a new formal claim.

## Can a ground theory directly run a word rewriting system?

[Issue 19](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/19). The suggestion that arbitrary semigroup presentations work here is incorrect. Concatenation in a semigroup is associative. A binary type constructor has no such background law. Replacing a ground subtree preserves its surrounding context, but an equation with a fixed terminal atom cannot instantiate that atom with arbitrary continuations. In fact one ground equality consequence is decidable by [congruence closure](../sources/README.md#decision-question-follow-up-13-december-2026). This rules out a reduction to a single such query.

Equating a fresh name with an input type also fails as a direct implementation of closed inhabitation. One free variable already has that type in some context. More strongly, the definition by itself is safe for every input without the fresh name, by interpreting the name by that type's denotation. The fixed-theory construction [C007](../research/claims/C007.md) supplies no varying input.

## Next question

Can the [tape operator proposal](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/22) make every such free-variable shortcut yield only an inert result? Neither shortcut above settles that question. No experiment or bounded exhaustion is used.
