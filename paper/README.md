# One redex is enough

[Read the four-page PDF](../output/pdf/one-redex-is-enough.pdf). This is a short research note, with [proof details](../research/claims/C004.md) and [literature](../sources/README.md). It states the calculus we use, explains the one-call reduction, gives the condition on types, and works two examples. The project is AI-assisted. This is not a peer-reviewed publication.

The Lean links name declarations in [the checked proof revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/e9bc59c4b4ad99f97d7eb86a13885625beb93dfc/formal). The source and typesetter are both in [build.py](build.py). Its layout helpers are adapted from [TLCA 12](https://github.com/mhenglein/TLCA-12-typability-hierarchy/blob/640e51034b547f65bfe92a5a3e16169ff4055ca4/paper/build.py), MIT.

Use Python 3.12 in a fresh environment. From the repository root run

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --check
```

Omit `--check` to regenerate the PDF. The builder uses curl to fetch the DejaVu 2.37 font archive and checks its SHA-256. For an offline build supply `--fonts /path/to/dejavu-fonts-ttf-2.37.zip`. It checks glyph coverage, margins, page count, text, link annotations, and unique declaration anchors. The check mode also compares the bytes. Update the pinned proof revision when changing a linked declaration. The Lean audit is [separate](../formal/README.md).
