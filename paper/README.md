# Which equations preserve normalization?

Read the [11-page paper](../output/pdf/tlca11.pdf) first. The [technical companion](../output/pdf/tlca11-safety.pdf) keeps all 45 page numbers used in earlier records. Both PDFs have bookmarks. Links in the footers open specific Lean declarations or the cited sources.

| Question | Paper | Companion |
| --- | --- | --- |
| What exactly is the condition? | [pp. 1–4](../output/pdf/tlca11.pdf) | [pp. 9–10](../output/pdf/tlca11-safety.pdf#page=9) |
| Why is the printed pair safe? | [p. 5](../output/pdf/tlca11.pdf#page=5) | [p. 11](../output/pdf/tlca11-safety.pdf#page=11) |
| Can a program decide safety? | [pp. 6–10](../output/pdf/tlca11.pdf#page=6) | [pp. 35–45](../output/pdf/tlca11-safety.pdf#page=35) |
| What is formalized? | [p. 11](../output/pdf/tlca11.pdf#page=11) | [Register model, p. 4](../output/pdf/tlca11-safety.pdf#page=4) and [numerical proof check, p. 45](../output/pdf/tlca11-safety.pdf#page=45) |

For the earlier single-equation reduction see companion pp. 1–8 and 12. Pages 13–20 examine cycles, growth and discarded arguments. Pages 21–26 cover the paired types for S,K trees. Pages 27–34 give the diagonal argument, bracket abstraction, search and coding. The [source guide](../sources/README.md) records prior work, hypotheses and the ordinary tape comparison.

## Rebuild

Use Python 3.12 at the repository root.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --check
```

Omit `--check` to regenerate both PDFs. For offline use pass `--fonts /path/to/fonts.zip` with the [DejaVu 2.37 archive](https://github.com/dejavu-fonts/dejavu-fonts/releases/download/version_2_37/dejavu-fonts-ttf-2.37.zip). Its required SHA-256 is `7576310b219e04159d35ff61dd4a4ec4cdba4f35c00e002a136f00e96a908b0a`.

The builder checks glyphs, margins, page count, extracted text, bookmarks and targets, author, link annotations and deterministic bytes. [Shared layout](layout.py) finds declaration lines in the checkout. The PDFs link to [the proof revision](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/286453504f87535be53e68d4a908227d9e839460). Keep that pin aligned with all linked declaration lines if proof files change. See [verification](../formal/README.md) to check the formal statements separately.
