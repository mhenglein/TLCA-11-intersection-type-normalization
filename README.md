# TLCA 11 · Equations on intersection types and strong normalization

[Problem 11](https://tlca.di.unito.it/opltlca/problem11.pdf) asks when equating intersection types still lets us guarantee that **every** beta reduction finishes. For example, does this pair of equations preserve that guarantee?

```text
a₁ = (a₂ → a₁) ∩ (a₁ → a₁)
a₂ = a₁ → a₂
```

Work in progress. [Read the exact target](research/problem.md) and [current results](STATE.md). Two routes are under investigation.

- [The example](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/2) · Compare two sets of terms, ordered in opposite directions, to explain why the second occurrence of a₁ as input may be harmless.
- [The general question](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/3) · Compare which applications are possible with and without equations. A decision procedure is a [separate objective](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/7).

## Check and contribute

Use Python 3.12 and [Lean](formal/lean-toolchain) via elan. Run these commands at the repository root.

```sh
python3.12 scripts/check.py
python3.12 scripts/check_formal.py
```

[Research index](research/INDEX.md) · [Sources](sources/README.md) · [Active issues](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues) · [Contributing](CONTRIBUTING.md)

This project uses the [frontier research template](https://github.com/mhenglein/frontier-research-template). Research and formalization are AI-assisted. Cite the exact revision and the original sources.
