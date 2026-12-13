# Safety of equations on intersection types

[Read the paper](../output/pdf/tlca11-safety.pdf). The first four pages give the example, method, direct nonrecognizability theorem and exact bound on the covered family. Pages 5 to 8 prove the table lemma, including the converse for open terms. Pages 9 to 11 give the sharp witness, the infinite criterion and the printed example. Page 12 preserves the alternative SSTS01 proof. Pages 13 to 15 give one unsafe equation under which no typable term can reach a cycle. Pages 16 and 17 give a stronger finite test and show why one path can miss a witness for the same theory. Page 18 shows how a discarded argument can cause a proposed encoding to fail. Page 19 proves a general safety theorem for identity demands. Page 20 gives a safe two-leaf tree where the same tests fail for S.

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

The formal links in the PDF point to checked repository revision `82325f34722ceb1ac34969887983edf7ac98c2c3`. The Lean proof is checked separately by the repository's standalone scripts.
