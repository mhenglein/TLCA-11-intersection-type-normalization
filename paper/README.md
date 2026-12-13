# Which equations preserve normalization?

Read the [11-page paper](../output/pdf/tlca11.pdf) first. The [technical companion](../output/pdf/tlca11-safety.pdf) keeps the first 45 pages in place and adds the single-equation proof on pp. 46–49. Both PDFs have bookmarks. Links in the footers open specific Lean declarations or the cited sources.

Edit the [main paper](tlca11.tex) and [companion](tlca11-safety.tex) directly in LaTeX. Both use [one local style](tlca11.sty). All displays, examples and citations are in the manuscripts. Neither needs external figures or a bibliography processor. The [BibTeX file](../sources/references.bib) gives the full reference data.

| Question | Paper | Companion |
| --- | --- | --- |
| What exactly is the condition? | [pp. 1–4](../output/pdf/tlca11.pdf) | [pp. 9–10](../output/pdf/tlca11-safety.pdf#page=9) |
| Why is the printed pair safe? | [p. 5](../output/pdf/tlca11.pdf#page=5) | [p. 11](../output/pdf/tlca11-safety.pdf#page=11) |
| Can a program decide safety? | [pp. 6–10](../output/pdf/tlca11.pdf#page=6) | [pp. 35–45](../output/pdf/tlca11-safety.pdf#page=35) |
| Can one equation express the same problem? | [pp. 1 and 11](../output/pdf/tlca11.pdf#page=11) | [pp. 46–49](../output/pdf/tlca11-safety.pdf#page=46) |
| What is formalized? | [p. 11](../output/pdf/tlca11.pdf#page=11) | [Register model, p. 4](../output/pdf/tlca11-safety.pdf#page=4) and [numerical proof check, p. 45](../output/pdf/tlca11-safety.pdf#page=45) |

For the earlier single-equation reduction see companion pp. 1–8 and 12. Pages 13–20 examine cycles, growth and discarded arguments. Pages 21–26 cover the paired types for S,K trees. Pages 27–34 give the diagonal argument, bracket abstraction, search and coding. The [source guide](../sources/README.md) records prior work, hypotheses and the ordinary tape comparison.

## Rebuild

Use [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) and Python 3.12 at the root of the repository or the [source download](https://mhenglein.github.io/TLCA-11-intersection-type-normalization/tlca11-latex.zip). The first run fetches TeX packages and DejaVu fonts through Tectonic. The archive contains only project files.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py
```

The command builds both manuscripts in sequence, then writes the results in `output/pdf/`. To edit just one paper, run `tectonic tlca11.tex` or `tectonic tlca11-safety.tex` inside `paper/`. Use the Python command for release builds. It fixes the build date and rejects layout warnings, missing glyphs, incorrect bookmarks, incomplete pages and link mismatches.

In a full checkout, verify both tracked PDFs without modifying them.

```sh
.venv/bin/python paper/build.py --check
```

This also checks every named Lean link against the local declaration and line. Keep the [proof revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/f856bce7494740226835a12891c0174136a15f11) in the style and companion p. 12 in sync when linked declarations move. Use `--offline` once Tectonic has cached all resources. The source download can build both papers without the Lean files. Use the [repository](https://github.com/mhenglein/TLCA-11-intersection-type-normalization) for proof checks, the checked PDFs and the linked research records.
