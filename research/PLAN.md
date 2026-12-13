# Proof routes and next work

Start with the [original target and conventions](problem.md). The [claims](INDEX.md) and [reviews](../reviews/2026-12-12-sharpness-and-scope.md) record the completed steps.

- [A001](approaches/A001.md) interprets equations by candidates. It gives the example and a family of finite sufficient certificates.
- [A002](approaches/A002.md) compares type tables. Its restricted form gives [the exact semantic test](claims/C004.md).
- [A003](approaches/A003.md) isolates [the optimal bound](claims/C006.md) and establishes [the limit on an individual match](claims/C007.md). The [standalone checker](../standalone/README.md) needs only Lean.
- [A004](approaches/A004.md) gives a computable packet test with a universal and an existential quantifier.
- [A005](approaches/A005.md) resolves [Q007](questions/Q007.md). [One program](claims/C009.md) must pass all demands. [The reduction](claims/C010.md) proves undecidability on singletons.
- [A006](approaches/A006.md) proves nonrecognizability directly. The [register simulation](claims/C011.md), [numerical diagonal](claims/C012.md), [exact covered class](claims/C013.md) and [cycle boundaries](claims/C014.md) share the same input language.
- [A007](approaches/A007.md) resolves [Q018](questions/Q018.md) negatively. [One unsafe equation](claims/C015.md) excludes every reachable finite cycle.
- [A008](approaches/A008.md) proves [a stronger test](claims/C016.md) sound and effective. The same-subject shortcut fails.
- [A009](approaches/A009.md) gives [a discarded-call example](claims/C017.md) and [a safety theorem](claims/C018.md) for arbitrary identity demands. [Q020](questions/Q020.md) tests the broader program encoding.
- [A010](approaches/A010.md) proves that [unrestricted marks](claims/C019.md) fail for S, even on one safe application. An interpretation for Q020 must control what arguments the marks can denote or change how application is tested.

The next question is [Q017](questions/Q017.md). [Q019](questions/Q019.md) allows the term to return under a surrounding expression with a substitution. This fits the new example. It is unknown whether every unsafe theory admits such a witness. An [opposing attack](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/64) tries to require termination of a particular computation by varying the finite theory. It must rule out every spurious diverging typing on the positive side. The covered class already has finite traces for all failures, so that construction alone cannot yield a higher lower bound.

[Q004](questions/Q004.md) remains separate. Does every safe theory have a candidate interpretation of the specified kind? The symbolic model for A005 only handles the generated theories. Before claiming work check [the state](../STATE.md), the relevant record and issue comments.
