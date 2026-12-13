# Research state

13 December 2026 · [Paper](output/pdf/tlca11-safety.pdf) · [Original problem](research/problem.md) · [Proof revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/7db990e9e16bda7034dd203bf70f7dd2301f09ef) · [Review](reviews/2026-12-13-register.md)

**Safety cannot even be recognized on singleton inputs.** A correct algorithm cannot eventually answer yes on every safe equation while never answering yes on unsafe ones. This holds for fixed Curry-style system D with full β-reduction. [The source](https://tlca.di.unito.it/opltlca/problem11.pdf) asks for a condition. [Q007](research/questions/Q007.md) is the separate decision question and is resolved.

## What is proved

- [C004](research/claims/C004.md) gives an exact infinite characterization. [C006](research/claims/C006.md) reduces every failure to a closed normal function applied to the identity, with a shortest terminating path of three steps. [C007](research/claims/C007.md) explains the limit of a single test at a fixed unsafe theory.
- [C001](research/claims/C001.md) verifies the example reported by David and Nour. [C005](research/claims/C005.md) gives a sufficient signed pattern. [C003](research/claims/C003.md) refutes a test based on balanced counts.
- [C009](research/claims/C009.md) turns a covered trace table into one equation. [C010](research/claims/C010.md) gives the first decision proof using the external SSTS01 theorem. [C011](research/claims/C011.md) and [C012](research/claims/C012.md) give a direct Lean proof through register acceptance, effective coding and a diagonal contradiction. The latter uses no external undecidability theorem.
- [C013](research/claims/C013.md) gives a decidable syntax class whose safe members are Π⁰₁-complete. [C014](research/claims/C014.md) classifies two finite witness predicates and gives a divergent term whose reducts never cycle. [C008](research/claims/C008.md) supplies the general Π⁰₂ upper bound.

## Open

- [Q017](research/questions/Q017.md) asks whether failure of safety is recognizable in general. The current bounds are Π⁰₁-hard and in Π⁰₂ for safety, including unrestricted singletons.
- [Q018](research/questions/Q018.md) asks whether some typable term reaches a cycle under every unsafe theory. Showing that one particular term cannot repeat does not decide it.
- [Q004](research/questions/Q004.md) asks whether every safe theory admits an exact candidate interpretation. The [fixed-context attempt](notes/2026-12-12-candidates.md) fails.

## Evidence and ownership

The [source receipt](results/register-check.json) records formal PASS with Lean 4.33.1. The [exact audit](formal/audit.json) covers 102 declarations. The [source-only check](standalone/README.md) covers 43 decision declarations. The [review](reviews/2026-12-13-register.md) distinguishes the formal results from ordinary interpretation in the arithmetic hierarchy. No registered numerical experiment is needed.

See [the integration issue](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/41) for the final main revision and releases, [earlier decision issue](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7), [sharp-bound work](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/16), [initial work](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/1) and [the index](research/INDEX.md). Review was AI-assisted. No external peer review, priority or TLCA acceptance is claimed. Check current issue comments before taking ownership.
