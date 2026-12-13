# Proof routes and next work

Start with the [original target and conventions](problem.md). The [claims](INDEX.md) and [latest review](../reviews/2026-12-13-models.md) record the completed steps.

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
- [A011](approaches/A011.md) proves [the full S,K equivalence](claims/C020.md) for [Q020](questions/Q020.md) by interpreting families of typings of one term.
- [A012](approaches/A012.md) combines [bracket abstraction](claims/C021.md), an exact register search and a [numerical diagonal](claims/C022.md). No program recognizes every failure without false positives. This answers [Q017](questions/Q017.md) and implies [incompleteness of the substitution test](claims/C023.md) in [Q019](questions/Q019.md).
- [A013](approaches/A013.md) resolves [Q022](questions/Q022.md). [One finite list](claims/C024.md) tests every input. A [proof comparison](claims/C025.md) supplies numerical membership. [C026](claims/C026.md) gives the exact degree and connects the two conventions.
- [A014](approaches/A014.md) separates [term inclusion](claims/C027.md) and the one-redex test from the complexity theorem. It checks shared proofs, readable accounts and the precise public artifact.
- [A015](approaches/A015.md) resolves [Q021](questions/Q021.md). [Two typed projections](claims/C028.md) give a [direct impossibility result](claims/C029.md) and [the full degree for one equation](claims/C030.md). The [outline](../notes/2026-12-13-single.md) and [extension](../notes/2026-12-13-single-degree.md) record the two reductions.
- [A016](approaches/A016.md) resolves [Q004](questions/Q004.md). The [candidate law](claims/C031.md) admits a divergent call when added to [a safe singleton](claims/C032.md). This separates safety from the exact model criterion.

## Review status

The [academic edition](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/119) leads with the single-equation classification, states the input promise and separates the semantic condition from the decision question. See [the reviews](../reviews/2026-12-13-models.md) and [the proof receipt](../results/models-check.json). Further work on alternative candidate operations would require a separate statement and issue. No submission or external review is implied.

## Publication requirement

From 13 December 2026 onward, [issue 107](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/107) requires editable, compilable LaTeX for both current papers and every later revision. Keep each source, its local style, figures, references and matching compiled PDF on public main. The README must link directly to the sources and PDFs. Build from clean source, verify the layout and citations, then verify public bytes and links before declaring publication complete.

Follow the [publication rules](../AGENTS.md#publishing-the-papers) for this edition and later updates. [Issue 123](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/123) records the conversion, the [internal reading](../reviews/2026-12-13-journal.md), both clean builds and the public download. Keep the technical companion and main article consistent.
