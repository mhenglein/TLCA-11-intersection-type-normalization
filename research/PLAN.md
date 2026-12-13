# Proof routes and next work

Start with the [original target and conventions](problem.md). The [claims](INDEX.md) and [reviews](../reviews/2026-12-12-sharpness-and-scope.md) record the completed steps.

- [A001](approaches/A001.md) interprets equations by candidates. It gives the example and a family of finite sufficient certificates.
- [A002](approaches/A002.md) compares type tables. Its restricted form gives [the exact semantic test](claims/C004.md).
- [A003](approaches/A003.md) isolates [the optimal bound](claims/C006.md) and establishes [the limit on an individual match](claims/C007.md). The [standalone checker](../standalone/README.md) needs only Lean.

The two further questions are independent. [Q004](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/4) concerns complete candidate models. [Q007](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7) concerns decidability. Before claiming new work read [the state](../STATE.md), the relevant record and issue comments. Keep limitations of any effective subclass separate from the unrestricted theorem.

[A004](approaches/A004.md) gives a computable test for a proposed proof and a bound, with both quantifiers explicit. For [issue 22](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/22), test whether one equation can force a computation by marking the arguments that carry a tape trace. Require both a typed divergent witness on acceptance and a model for all open typings otherwise. Keep source hardness and the computability of the map explicit.
