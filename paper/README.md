# Safety of equations on intersection types

The canonical paper is [Safety of equations on intersection types](../output/pdf/tlca11-safety.pdf). It unifies the former one-redex, certificate-depth and one-equation notes. The main result is that safety is undecidable, even for one equation of the form `T = T ∩ U`.

The paper uses Curry-style system D with fixed equations, binary intersection, full beta reduction and arbitrary finite contexts. It states the exact infinitary table criterion, the finite certificate characterization, the signed safe pattern, the balanced negative control and the checked SSTS01 reduction. The external undecidability theorem is cited explicitly. No priority or peer-review claim is made.

## Rebuild and check

Use Python 3.12. From the repository root run

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --fonts /path/to/fonts.zip
.venv/bin/python paper/build.py --fonts /path/to/fonts.zip --check
```

The font archive is DejaVu 2.37 with SHA-256 `7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a`. Omit `--fonts` when network access is available. The builder checks page count, text extraction, glyph coverage, margins, link annotations and deterministic bytes. It emits `output/pdf/tlca11-safety.pdf`.

The formal links in the PDF point to checked repository revision `7c6483a8b478babbb46e50572d80ad85b211a01f`. The Lean proof is checked separately by the repository's standalone scripts.
