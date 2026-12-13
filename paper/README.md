# Safety is undecidable for one equation

[Read the four-page proof](../output/pdf/one-equation.pdf). [C009](../research/claims/C009.md) gives the detailed model argument and [C010](../research/claims/C010.md) gives the source reduction. The [source guide](../sources/README.md#source-of-the-lower-bound) explains the external theorem. Lean checks the reduction, including the converse for every open term.

With the environment below, run `.venv/bin/python paper/reduction.py --check` from the root. The [builder](reduction.py) pins [the checked Lean revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/026f40deea5f4f5015c7d2ce7416e6a1e337c563) separately from the appendices. It checks text, margins, 29 links and byte identity.

# One redex is enough

[Read the four-page PDF](../output/pdf/one-redex-is-enough.pdf). This is a short research note, with [proof details](../research/claims/C004.md) and [literature](../sources/README.md). It states the calculus we use, explains the one-call reduction, gives the condition on types, and works two examples. The project is AI-assisted. This is not a peer-reviewed publication.

| Page | Claim | Lean entry point |
| --- | --- | --- |
| 1 | The three-step criterion and sharp witness | [finite_three_iff, sharp_probe and sharp_example](../standalone/OneRedex.lean) |
| 2 | The same variable works at every application. Two steps force termination. | [guarded and make_probe](../standalone/OneRedex/Guard.lean) · [two_steps_force_strong](../standalone/OneRedex/Optimal.lean) |
| 3 | One construction, two evaluations and a fixed-theory limit | [tlca11](../formal/FrontierResearch/Identity.lean) · [worked_table](../formal/FrontierResearch/Witness.lean) · [individual_test](../formal/FrontierResearch/Scope.lean) |
| 4 | A signed construction proves the printed pair safe. Balanced counts can fail. | [signed_safe](../formal/FrontierResearch/Signed.lean) · [printed_safe](../formal/FrontierResearch/Example.lean) · [balanced_unsafe](../formal/FrontierResearch/Balanced.lean) |

The Lean links name declarations in [the checked proof revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/fbd20c752275cbb462a7147eff23ade5dc9c937d). The PDF pins the Lean snapshot separately from the paper. The linked files are byte-identical in both revisions. This lets readers inspect the checked definitions even if documentation changes later. The source and typesetter are both in [build.py](build.py). Its layout helpers are adapted from [TLCA 12](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/640e51034b547f65bfe92a5a3e16169ff4055ca4/paper/build.py), MIT.

Use Python 3.12 in a fresh environment. From the repository root run

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --check
```

Omit `--check` to regenerate the PDF. The builder uses curl to fetch the DejaVu 2.37 font archive and checks its SHA-256. For an offline build supply `--fonts /path/to/dejavu-fonts-ttf-2.37.zip`. It checks glyph coverage, margins, page count, text, link annotations, and unique declaration anchors. The check mode also compares the bytes. Update the pinned proof revision when changing a linked declaration. The Lean audit is [separate](../formal/README.md).

## Decision question

[How deep can a typed term reduce?](../output/pdf/certificates-and-depth.pdf) gives the [packet theorem](../research/claims/C008.md). With the same dependencies and optional font archive run `.venv/bin/python paper/depth.py --check` from the root. The [source](depth.py) reuses the first paper's layout. The 11 annotations include the original problem, nine Lean anchors pinned to the checked proof and a related first-order result. The coding corollary is on paper.
