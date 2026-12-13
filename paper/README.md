# Safety of equations on intersection types

[Read the paper](../output/pdf/tlca11-safety.pdf). The first four pages give the example, method, direct nonrecognizability theorem and exact bound on the covered family. Pages 5 to 8 prove the table lemma, including the converse for open terms. Pages 9 to 11 give the sharp witness, the infinite criterion and the printed example. Page 12 preserves the alternative SSTS01 proof. Pages 13 to 15 give one unsafe equation under which no typable term can reach a cycle.

The direct proof uses an explicit register model in Lean. The paper explains its ordinary computability interpretation. Only the alternative argument uses an external undecidability theorem. The underlying conventions are [fixed here](../research/problem.md). See the [source guide](../sources/README.md) for provenance.

## Rebuild and check

Use Python 3.12. From the repository root run

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --fonts /path/to/fonts.zip
.venv/bin/python paper/build.py --fonts /path/to/fonts.zip --check
```

The font archive is DejaVu 2.37 with SHA-256 `7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a`. Omit `--fonts` when network access is available. The builder checks page count, text extraction, glyph coverage, margins, link annotations and deterministic bytes. It emits `output/pdf/tlca11-safety.pdf`.

The formal links in the PDF point to checked repository revision `1d97148e1e5aaf58f066885dfd00f80cbbd81818`. The Lean proof is checked separately by the repository's standalone scripts.
