# Research state

13 December 2026 · [Paper](output/pdf/tlca11-safety.pdf) · [Original problem](research/problem.md) · [Proof revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/badc35c2d275cdf3a24b8a29c380152de4f3465a) · [Review](reviews/2026-12-13-columns.md)

**Safety cannot even be recognized on singleton inputs.** A correct algorithm cannot eventually answer yes on every safe equation while never answering yes on unsafe ones. This holds for fixed Curry-style system D with full β-reduction. [The source](https://tlca.di.unito.it/opltlca/problem11.pdf) asks for a condition. [Q007](research/questions/Q007.md) is the separate decision question and is resolved.

## What is proved

- [C004](research/claims/C004.md) gives an exact infinite characterization. [C006](research/claims/C006.md) reduces every failure to a closed normal function applied to the identity, with a shortest terminating path of three steps. [C007](research/claims/C007.md) explains the limit of a single test at a fixed unsafe theory.
- [C001](research/claims/C001.md) verifies the example reported by David and Nour. [C005](research/claims/C005.md) gives a sufficient signed pattern. [C003](research/claims/C003.md) refutes a test based on balanced counts.
- [C009](research/claims/C009.md) turns a covered trace table into one equation. [C010](research/claims/C010.md) gives the first decision proof using the external SSTS01 theorem. [C011](research/claims/C011.md) and [C012](research/claims/C012.md) give a direct Lean proof through register acceptance, effective coding and a diagonal contradiction. The latter uses no external undecidability theorem.
- [C013](research/claims/C013.md) gives a decidable syntax class whose safe members are Π⁰₁-complete. [C014](research/claims/C014.md) classifies two finite witness predicates and gives a divergent term whose reducts never cycle. [C008](research/claims/C008.md) supplies the general Π⁰₂ upper bound.
- [C015](research/claims/C015.md) resolves [Q018](research/questions/Q018.md). One equation admits infinite reduction, yet no typable subject reaches a nonempty cycle.
- [C016](research/claims/C016.md) checks returns to a substitution instance inside a context. This covers strictly more theories than cycles. A divergent term can evade this test even though another term under the same equations passes.
- [C017](research/claims/C017.md) shows how a discarded call can defeat an encoding. [C018](research/claims/C018.md) proves safety for arbitrary identity demands from two distinct test atoms. A two-equation family is safe exactly when these atoms differ.
- [C019](research/claims/C019.md) shows why these tests fail for S. The three equations for S S are safe, yet no stable interpretation with unrestricted fresh marks on four input atoms validates them.
- [C020](research/claims/C020.md) answers [Q020](research/questions/Q020.md). For each S,K tree the paired list is safe exactly when the tree strongly normalizes.

## Open

- [Q017](research/questions/Q017.md) asks whether failure of safety is recognizable in general. The current bounds are Π⁰₁-hard and in Π⁰₂ for safety, including unrestricted singletons.
- [Q019](research/questions/Q019.md) asks whether a substitution instance returning within a context suffices. See the active [recognition issue](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/52) and [the opposing construction](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/64) before claiming work. The [growth test](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/60) has a sound checker and an open converse.
- The remaining source step for Q017 is to rule out a recognizer for non-normalization on the printed trees. [Bracket abstraction](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/79) and [the proposed diagonal](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/80) address this.
- [Q004](research/questions/Q004.md) asks whether every safe theory admits an exact candidate interpretation. The [fixed-context attempt](notes/2026-12-12-candidates.md) fails.

## Evidence and ownership

The [source receipt](results/columns-check.json) records formal PASS with Lean 4.33.1. The [exact audit](formal/audit.json) covers 185 declarations. The [source-only check](standalone/README.md) covers 126 declarations. The [review](reviews/2026-12-13-columns.md) records the independent objections and the distinction between constant and mixed choices of a meet. No registered numerical experiment is needed.

See [recognition progress](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/52), [cycle separation](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/53) and [the earlier integration issue](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/41) for the final main revision and releases, [earlier decision issue](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7), [sharp-bound work](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/16), [initial work](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/1) and [the index](research/INDEX.md). Review was AI-assisted. No external peer review, priority or TLCA acceptance is claimed. Check current issue comments before taking ownership.
