#!/usr/bin/env python3
"""Build both articles in isolation and verify the finished PDF files."""
import argparse
from hashlib import sha256
from itertools import groupby
import os
from pathlib import Path
import re
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / "output/pdf"
REPO = "https://github.com/mhenglein/TLCA-11-intersection-type-normalization"
STYLE = HERE / "tlca11.sty"
REV = re.search(r"\\newcommand\{\\ProofRevision\}\{([a-f0-9]{40})\}", STYLE.read_text())[1]
PAPERS = {
    "tlca11": "Strong normalization with one intersection-type equation",
    "tlca11-safety": "Safety of equations on intersection types: Technical companion",
}
LINK = re.compile(r"\\Lean\{([^}]+)\}\{([^}]+)\}\{(\d+)\}")


def proof_links(source, checkout):
    for file, name, number in LINK.findall(source):
        if not re.fullmatch(r"(?:formal|standalone)/[A-Za-z0-9_/]+\.lean", file):
            raise ValueError(f"Invalid proof path {file}")
        if checkout:
            lines = (ROOT / file).read_text().splitlines()
            pattern = r"(?:theorem|def|noncomputable def|abbrev|inductive|structure) "
            declaration = re.compile(pattern + re.escape(name) + r"(?=$|\s)")
            if [i for i, line in enumerate(lines, 1) if declaration.match(line)] != [int(number)]:
                raise ValueError(f"Check {file}:{number} for {name}")
        yield f"{REPO}/blob/{REV}/{file}#L{number}"


def outline_items(outline):
    for item in outline:
        if isinstance(item, list):
            yield from outline_items(item)
        else:
            yield item


def verify(pdf, folder, checkout):
    doc = PdfReader(pdf, strict=True)
    if doc.metadata.author != "Marcus Henglein" or doc.metadata.title != PAPERS[pdf.stem]:
        raise ValueError(f"Unexpected metadata in {pdf.name}")
    marks = list(outline_items(doc.outline))
    if not marks or marks[-1].title != "References":
        raise ValueError(f"Incomplete outline in {pdf.name}")
    for mark in marks:
        if not mark.title or doc.get_destination_page_number(mark) not in range(len(doc.pages)):
            raise ValueError(f"Broken bookmark {mark.title!r}")

    source = (folder / f"{pdf.stem}.tex").read_text()
    for part in re.findall(r"\\input\{([a-z-]+)\}", source):
        source += (folder / f"{part}.tex").read_text()
    if r"\documentclass[11pt,a4paper]{article}" not in source or r"\begin{PaperPage}" in source:
        raise ValueError(f"Check article layout in {pdf.stem}.tex")
    names = doc.named_destinations
    urls, texts = [], []
    internal = 0
    for i, page in enumerate(doc.pages, 1):
        label = f"{pdf.name} page {i}"
        text = "".join(page.extract_text().split())
        texts.append(text)
        if not text.endswith(str(i)) or len(text) <= len(str(i)) or "??" in text:
            raise ValueError(f"Check text, references and page number on {label}")
        if abs(page.mediabox.width - 595.28) > 1 or abs(page.mediabox.height - 841.89) > 1:
            raise ValueError(f"Not A4 on {label}")
        for ref in page.get("/Annots", []):
            annotation = ref.get_object()
            x, y, right, top = annotation["/Rect"]
            if not (0 <= x < right <= page.mediabox.width and 0 <= y < top <= page.mediabox.height):
                raise ValueError(f"Link outside {label}")
            action = annotation["/A"]
            if action["/S"] == "/GoTo":
                dest = names.get(action["/D"])
                if dest is None or doc.get_destination_page_number(dest) not in range(len(doc.pages)):
                    raise ValueError(f"Broken internal link on {label}")
                internal += 1
            elif action["/S"] == "/URI" and action["/URI"].startswith("https://"):
                urls.append(action["/URI"])
            else:
                raise ValueError(f"Unexpected link on {label}")

    if not internal or REV[:12] not in "".join(texts):
        raise ValueError(f"Check citations and proof revision in {pdf.name}")
    # A link spanning several lines has one annotation per line.
    actual = [url for url in urls if ".lean#L" in url]
    expected = list(proof_links(source, checkout))
    if not expected or [u for u, _ in groupby(actual)] != [u for u, _ in groupby(expected)]:
        raise ValueError(f"Check Lean links in {pdf.name}")
    for url in re.findall(r"\\href\{(https://[^}]+)\}", source):
        if url.replace(r"\#", "#") not in urls:
            raise ValueError(f"Missing link {url} in {pdf.name}")
    print(f"{pdf.name}: {len(doc.pages)} pages, {len(marks)} bookmarks, {internal} internal, "
          f"{len(urls)} external, {len(expected)} Lean references, SHA-256 {sha256(pdf.read_bytes()).hexdigest()}")


def report_difference(saved, built):
    """Locate a cross-platform discrepancy without relaxing byte equality."""
    a, b = PdfReader(saved), PdfReader(built)
    print(f"Sizes: {saved.stat().st_size} committed, {built.stat().st_size} rebuilt")
    for i, (left, right) in enumerate(zip(a.pages, b.pages), 1):
        old = left.get_contents().get_data()
        new = right.get_contents().get_data()
        if old != new:
            k = next((j for j, (x, y) in enumerate(zip(old, new)) if x != y), min(len(old), len(new)))
            window = slice(max(0, k - 64), k + 80)
            print(f"Page {i}, content byte {k}: {old[window]!r} vs {new[window]!r}")
    for n in sorted(a.xref[0].keys() & b.xref[0].keys()):
        x, y = a.get_object(n), b.get_object(n)
        if not hasattr(x, "get_data") or not hasattr(y, "get_data") or x.get("/Type") == "/XRef":
            continue
        old, new = x.get_data(), y.get_data()
        if old != new:
            k = next((j for j, (l, r) in enumerate(zip(old, new)) if l != r), min(len(old), len(new)))
            window = slice(max(0, k - 40), k + 60)
            print(f"Stream {n} ({x.get('/Type')}), byte {k}: {old[window]!r} vs {new[window]!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare both PDFs with the checkout")
    parser.add_argument("--offline", action="store_true", help="use only cached TeX packages and fonts")
    args = parser.parse_args()
    checkout = (ROOT / "formal").is_dir() or (ROOT / "standalone").is_dir()
    if args.check and not checkout:
        parser.error("--check requires the full repository. Omit it to build the source download.")
    version = subprocess.check_output(["tectonic", "--version"], text=True, timeout=10).strip()
    if version != "Tectonic 0.17.0":
        parser.error(f"expected Tectonic 0.17.0, found {version}")
    cmd = ["tectonic", "-Z", "deterministic-mode", "--keep-logs", "--keep-intermediates"]
    if args.offline:
        cmd.append("--only-cached")
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000", TZ="UTC")
    with TemporaryDirectory() as scratch:
        folder = Path(scratch)
        copyfile(STYLE, folder / STYLE.name)
        copyfile(ROOT / "sources/references.bib", folder / "references.bib")
        for tex in HERE.glob("*.tex"):
            copyfile(tex, folder / tex.name)
        for name in PAPERS:
            subprocess.run([*cmd, f"{name}.tex"], cwd=folder, check=True, env=env, timeout=180)
            for suffix in ("log", "blg"):
                log = (folder / f"{name}.{suffix}").read_text()
                problem = re.search(r"(?m)^(?:Overfull|Missing character|.*Warning:|Warning--).*", log)
                if problem:
                    raise ValueError(f"{name}.{suffix}: {problem[0]}")
            pdf = folder / f"{name}.pdf"
            verify(pdf, folder, checkout)
            if args.check and pdf.read_bytes() != (OUT / pdf.name).read_bytes():
                report_difference(OUT / pdf.name, pdf)
                raise ValueError(f"Committed {pdf.name} differs from this rebuild")
        if not args.check:
            OUT.mkdir(parents=True, exist_ok=True)
            for name in PAPERS:
                copyfile(folder / f"{name}.pdf", OUT / f"{name}.pdf")


if __name__ == "__main__":
    main()
