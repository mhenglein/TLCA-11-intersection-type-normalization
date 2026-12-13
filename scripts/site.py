#!/usr/bin/env python3
"""Build the public guide from the reviewed PDFs, Lean statements and audit."""
from html import escape
import json
from pathlib import Path
import re
from shutil import copyfile
import subprocess
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/mhenglein/TLCA-11-intersection-type-normalization"
SITE = ROOT / "site"
ASSETS = ("paths.svg", "style.css", "search.js")
PAPERS = ("tlca11.pdf", "tlca11-safety.pdf")
MANUSCRIPTS = (
    "paper/tlca11.tex", "paper/tlca11-safety.tex", "paper/tlca11.sty",
    "paper/traces.tex", "paper/search.tex",
    "paper/build.py", "paper/requirements.txt", "paper/README.md", "sources/references.bib", "LICENSE",
)


def statements(signature_rows, audits, source):
    names = [row["name"] for row in signature_rows]
    if not names or names != [row["name"] for row in audits] or len(names) != len(set(names)):
        raise ValueError("Run the Lean export again. The statement list and audit differ.")
    for row, audit in zip(signature_rows, audits, strict=True):
        name, path, line = row["name"], row["file"], row["line"]
        if not re.fullmatch(r"(?:formal|standalone)/[A-Za-z0-9_/]+\.lean", path):
            raise ValueError(f"Invalid proof path for {name}")
        lines = (ROOT / path).read_text().splitlines()
        if not 1 <= line <= len(lines) or not row["type"].strip():
            raise ValueError(f"Missing source or type for {name}")
        if name.split(".")[-1] not in lines[line - 1]:
            raise ValueError(f"Source line no longer names {name}")
        link = f"{source}{path}#L{line}"
        tag = " data-standalone" if audit["standalone"] else ""
        axes = ", ".join(audit["allowed_axioms"]) or "none"
        label = Path(path).stem
        yield f"""<details id="{escape(name)}"{tag}>
<summary><code>{escape(name)}</code> <span>{label}.lean</span></summary>
<pre><code>{escape(row['type'])}</code></pre>
<p>Axioms · {escape(axes)}</p>
<p><a href="{link}">{path} · line {line} ↗</a> &nbsp; <a href="#{escape(name)}">Permalink</a></p>
</details>"""


def build(out):
    signatures = json.loads((ROOT / "docs/lean.json").read_text())
    audits = json.loads((ROOT / "formal/audit.json").read_text())["declarations"]
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    source = f"{REPO}/blob/{sha}/"
    entries = "\n".join(statements(signatures, audits, source))
    out.mkdir(parents=True, exist_ok=True)
    page = (SITE / "page.html").read_text()
    for file, title in [("index", "Intersection types and normalization"), ("proofs", "Lean proofs")]:
        body = (SITE / f"{file}.html").read_text()
        html = page.replace("{{content}}", body).replace("{{title}}", title)
        html = html.replace("{{source}}", source).replace("{{repo}}", REPO)
        html = html.replace("{{count}}", str(len(audits))).replace("{{entries}}", entries)
        (out / f"{file}.html").write_text(html)
    for file in ASSETS:
        copyfile(SITE / file, out / file)
    for file in PAPERS:
        copyfile(ROOT / "output/pdf" / file, out / file)
    copyfile(ROOT / "CITATION.cff", out / "CITATION.cff")
    # Omit local timestamps and permissions so rebuilds produce the same archive.
    with ZipFile(out / "tlca11-latex.zip", "w") as bundle:
        for file in MANUSCRIPTS:
            bundle.writestr(ZipInfo(file, (2026, 12, 13, 0, 0, 0)), (ROOT / file).read_bytes())
    print(f"Built {len(audits)} Lean statements at {sha}")


if __name__ == "__main__":
    build(ROOT / "work/site")
