# Research state

14 December 2026 · [Main paper](output/pdf/tlca11.pdf) · [Companion](output/pdf/tlca11-safety.pdf) · [LaTeX and build](paper/README.md) · [Original problem](research/problem.md) · [Paper proof revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/47b350d482f499d27d9d6abe51e9d43ae28f4d04) · [Paper review](reviews/2026-12-13-journal.md)

**Which equations are safe?** In the chosen Curry-style system D, exactly those that type [no new terms](research/claims/C027.md). The [test on type tables](research/claims/C004.md) checks one shape of call. It is exact and infinite. The [original sheet](https://tlca.di.unito.it/opltlca/problem11.pdf) asks for a condition and leaves the base typing rules implicit.

**Can an algorithm decide safety?** Safety is Π⁰₂-complete. [Q022](research/questions/Q022.md) is resolved. See [Companion, §§9–10](output/pdf/tlca11-safety.pdf#page=32), the [Lean theorem](formal/FrontierResearch/Total/Completeness.lean) and [issue 87](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/87). The classification covers all finite lists and both primitive and register-decidable tests. The tape and register comparison is an [ordinary argument](sources/README.md#exact-degree-for-finite-lists).

Neither safety nor unsafety is recognizable for arbitrary finite equation lists. [Q007](research/questions/Q007.md) and [Q017](research/questions/Q017.md) are resolved. Both results hold for **one equation**. [Q021](research/questions/Q021.md) is resolved. See [the proof in §11](output/pdf/tlca11-safety.pdf#page=43), [the exact register theorem](formal/FrontierResearch/OneEquation/Conflict.lean) and [issue 86](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/86).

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
- [C021](research/claims/C021.md) gives a translation from closed lambda terms preserving and reflecting strong normalization. [C022](research/claims/C022.md) reduces nonacceptance to unsafety and rules out a register recognizer even on paired lists.
- [C023](research/claims/C023.md) resolves [Q019](research/questions/Q019.md). Some unsafe lists have no witness even when a return to a substitution instance inside a context is allowed. This is an ordinary enumeration corollary.
- [C024](research/claims/C024.md) proves that one fixed list tests all numeral calls and still excludes every unintended divergence on the positive side.
- [C025](research/claims/C025.md) checks membership on numbers, including malformed codes, by comparing typings of the same term.
- [C026](research/claims/C026.md) proves Π⁰₂-completeness. The reduction is primitive recursive and outputs only valid finite lists.
- [C027](research/claims/C027.md) isolates the ordinary typing of the identical subject used in C025.
- [C028](research/claims/C028.md) uses two projections to preserve the tree test under one equation. [C029](research/claims/C029.md) rules out recognition of unsafe singletons. [C030](research/claims/C030.md) preserves the Π⁰₂ bound for this restriction.
- [C031](research/claims/C031.md) and [C032](research/claims/C032.md) resolve [Q004](research/questions/Q004.md) negatively. One safe equation has no valuation into the exact candidates of [Sound.lean](formal/FrontierResearch/Sound.lean). Adding an idempotence equation, itself safe, admits a loop.

## Scope and remaining work

All questions in the current [registry](research/INDEX.md) have an outcome. The [answer to issue 4](output/pdf/tlca11.pdf#page=11) concerns literal intersection and the specified arrow on candidates. Other operations or a different congruence would be separate problems. The [fixed-context attempt](notes/2026-12-12-candidates.md) remains a useful failed construction. External peer review is outstanding.

## Evidence and ownership

[Issue 128](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/128) · [A017](research/approaches/A017.md) · Codex p11-short on `codex/tlca-11-20261214` is verifying a [shorter proof](research/claims/C032.md#short-proof) with [eight project modules](formal/FrontierResearch/ShapeTest/Short.lean). The new proof uses the same ground equation and loop as §7. The published edition and its original proof remain available.

[Issue 123](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/123) records the journal-style edition, the [internal reading and checks](reviews/2026-12-13-journal.md) and the public source archive. The [publication rules](AGENTS.md#publishing-the-papers) apply to both manuscripts. That edition left the mathematical claims and audited Lean sources unchanged.

[A016](research/approaches/A016.md) records [issue 4](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/4). [Issue 119](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/119) records the academic edition. At the paper proof revision the full audit checked 391 declarations with Lean 4.33.1. The two standalone checks covered 332 decision and model results and 15 witness results. All three included fresh kernel replay. See the [clean proof receipt](results/models-check.json), [model review](reviews/2026-12-13-models.md), [singleton review](reviews/2026-12-13-single.md), [branch inventory](notes/2026-12-13-branches.md) and [proof guide](https://mhenglein.github.io/TLCA-11-intersection-type-normalization/proofs.html).

The [earlier receipt](results/complexity-check.json) and [its review](reviews/2026-12-13-complexity.md) concern the previous version with 321 full reports and 262 decision reports. No numerical experiment is registered.

See [the complexity integration](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/87), [recognition progress](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/52), [cycle separation](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/53) and [the earlier integration issue](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/41) for the final main revision and releases, [earlier decision issue](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7), [sharp-bound work](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/16), [initial work](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/1) and [the index](research/INDEX.md). Review was AI-assisted. No external peer review, priority or TLCA acceptance is claimed. Check current issue comments before taking ownership.
