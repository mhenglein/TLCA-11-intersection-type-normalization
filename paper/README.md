# Strong normalization with one intersection-type equation

Read the [main article](../output/pdf/tlca11.pdf) first. The [technical companion](../output/pdf/tlca11-safety.pdf) gives the full constructions and negative examples. Both PDFs have clickable references, bookmarks and a verification appendix with links to Lean.

| Question | Main article | Companion |
| --- | --- | --- |
| Which equations are safe? | [§3.1](../output/pdf/tlca11.pdf#page=3) | [§3](../output/pdf/tlca11-safety.pdf#page=9) |
| Why is the example on the sheet safe? | [§3.3](../output/pdf/tlca11.pdf#page=5) | [§3.2](../output/pdf/tlca11-safety.pdf#page=11) |
| Can an algorithm decide safety? | [§4.1](../output/pdf/tlca11.pdf#page=5) | [§9](../output/pdf/tlca11-safety.pdf#page=32) |
| How does the proof handle all typings? | [§5.1](../output/pdf/tlca11.pdf#page=8) | [§10](../output/pdf/tlca11-safety.pdf#page=36) |
| Why is one equation enough? | [§6.1](../output/pdf/tlca11.pdf#page=10) | [§11](../output/pdf/tlca11-safety.pdf#page=43) |
| Is an exact candidate model necessary? | [§7](../output/pdf/tlca11.pdf#page=11) | [§12](../output/pdf/tlca11-safety.pdf#page=46) |
| Where are the induction details? | [Appendix A](../output/pdf/tlca11.pdf#page=14) | [§7.3](../output/pdf/tlca11-safety.pdf#page=25) |
| What did Lean check? | [Appendix C](../output/pdf/tlca11.pdf#page=17) | [Appendix A](../output/pdf/tlca11-safety.pdf#page=48) |

The companion develops the earlier register reduction in §§1–2 and the rewriting alternative in §3.3. Sections 4–5 examine cycles, growing terms and discarded arguments. Sections 6–8 develop the tree reduction, diagonal search and coding. The [source guide](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/main/sources/README.md) records attribution, hypotheses and the ordinary tape comparison.

## Rebuild

Install [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) and Python 3.12. From the repository root or the root of the extracted [LaTeX project](https://mhenglein.github.io/TLCA-11-intersection-type-normalization/tlca11-latex.zip), set up the Python environment once.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
```

Build both PDFs with one command.

```sh
.venv/bin/python paper/build.py
```

The first run fetches TeX packages and Latin Modern fonts through Tectonic. The script stages the manuscripts, local style and bibliography in a fresh directory, runs LaTeX and BibTeX, checks both results and writes them to `output/pdf/`. Add `--offline` once all resources are cached. A build from the download needs no Lean installation or Git checkout.

In a full checkout, compare clean builds with the published files without modifying them.

```sh
.venv/bin/python paper/build.py --check
```

The checks cover page geometry, text, missing glyphs, references, bookmarks, link positions and targets. In the full repository they also compare each linked Lean declaration name and line with the local source. For the proof and axiom checks see the [reproduction guide](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/main/docs/reproduction.md).

## Editing

The authoritative sources are the [article](tlca11.tex) and [companion](tlca11-safety.tex). The companion includes [trace and tree arguments](traces.tex) and [search, classification and model arguments](search.tex). Both papers use the [shared style](tlca11.sty) and [BibTeX database](../sources/references.bib). There are no external figures.

Follow the [publication rules](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/main/AGENTS.md#publishing-the-papers). Keep the [proof revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/47b350d482f499d27d9d6abe51e9d43ae28f4d04) in the style and the printed verification appendices in sync. Inspect the rendered pages and update reading-guide links after changes. Run `python3.12 scripts/site.py` in a committed checkout to generate the public guide and `work/site/tlca11-latex.zip`.
