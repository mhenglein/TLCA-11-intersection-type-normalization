#!/usr/bin/env python3
"""Typeset the two manuscripts in isolation. Verify before replacing either PDF."""
import argparse
from hashlib import sha256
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
PAPERS = {"tlca11": 18, "tlca11-safety": 51}
LINK = re.compile(r"\\Lean\{([^}]+)\}\{([^}]+)\}\{(\d+)\}|\\External\{([^}]+)\}")


def targets(source, checkout):
    for file, name, number, url in LINK.findall(source):
        if url:
            yield url.replace(r"\#", "#")
            continue
        if not re.fullmatch(r"(?:formal|standalone)/[A-Za-z0-9_/]+\.lean", file):
            raise ValueError(f"Invalid Lean source path {file}")
        if checkout:
            lines = (ROOT / file).read_text().splitlines()
            pattern = r"(?:theorem|def|noncomputable def|abbrev|inductive|structure) "
            declaration = re.compile(pattern + re.escape(name) + r"(?=$|\s)")
            if [i for i, line in enumerate(lines, 1) if declaration.match(line)] != [int(number)]:
                raise ValueError(f"Check {file}:{number} for {name}")
        yield f"{REPO}/blob/{REV}/{file}#L{number}"


def verify(pdf, source, count, checkout):
    doc = PdfReader(pdf, strict=True)
    title, total = re.search(r"\\PaperTitle\{([^}]+)\}\{(\d+)\}", source).groups()
    pages = re.split(r"\\begin\{PaperPage\}\{[^}]+\}\{([^}]+)\}", source)
    if doc.metadata.author != "Marcus Henglein" or doc.metadata.title != title:
        raise ValueError(f"Unexpected metadata in {pdf.name}")
    if not int(total) == len(doc.pages) == len(doc.outline) == len(pages[1::2]) == count:
        raise ValueError(f"Check page count and bookmarks in {pdf.name}")
    links = 0
    for i, (page, mark, heading, body) in enumerate(zip(
            doc.pages, doc.outline, pages[1::2], pages[2::2], strict=True)):
        label = f"{pdf.name} page {i + 1}"
        if mark.title != heading or doc.get_destination_page_number(mark) != i:
            raise ValueError(f"Wrong bookmark on {label}")
        text = "".join(page.extract_text().split())
        if "".join(heading.split()) not in text or not text.endswith(f"{i+1}/{count}") or len(text) < 500:
            raise ValueError(f"Incomplete text on {label}")
        if ((pdf.name == "tlca11-safety.pdf" and i == 11) or (pdf.name == "tlca11.pdf" and i == 17)) and REV[:12] not in text:
            raise ValueError(f"Update the visible proof revision on {label}")
        annotations = [a.get_object() for a in page["/Annots"]]
        if [a["/A"]["/URI"] for a in annotations] != list(targets(body, checkout)):
            raise ValueError(f"Links differ from the manuscript on {label}")
        for link in annotations:
            x, y, right, top = link["/Rect"]
            if not (0 <= x < right <= page.mediabox.width and 0 <= y < top <= page.mediabox.height):
                raise ValueError(f"Link outside {label}")
        links += len(annotations)
    print(f"{pdf.name}: {count} pages and bookmarks, {links} links, SHA-256 {sha256(pdf.read_bytes()).hexdigest()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the checkout and compare PDF bytes")
    parser.add_argument("--offline", action="store_true", help="use only cached TeX packages and fonts")
    args = parser.parse_args()
    checkout = (ROOT / "formal").is_dir() or (ROOT / "standalone").is_dir()
    if args.check and not checkout:
        parser.error("--check requires the full repository. Omit it to build the source download.")
    version = subprocess.check_output(["tectonic", "--version"], text=True, timeout=10).strip()
    if version != "Tectonic 0.17.0":
        parser.error(f"expected Tectonic 0.17.0, found {version}")
    cmd = ["tectonic", "-Z", "deterministic-mode", "--keep-logs"]
    if args.offline:
        cmd.append("--only-cached")
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000", TZ="UTC")
    with TemporaryDirectory() as scratch:
        folder = Path(scratch)
        copyfile(STYLE, folder / STYLE.name)
        for name, count in PAPERS.items():
            tex = HERE / f"{name}.tex"
            copyfile(tex, folder / tex.name)
            subprocess.run([*cmd, tex.name], cwd=folder, check=True, env=env, timeout=180)
            log = (folder / f"{name}.log").read_text()
            problem = re.search(r"(?m)^(?:Overfull|Missing character|.*Warning:).*", log)
            if problem:
                raise ValueError(f"{tex.name}: {problem[0]}")
            pdf = folder / f"{name}.pdf"
            verify(pdf, tex.read_text(), count, checkout)
            if args.check and pdf.read_bytes() != (OUT / pdf.name).read_bytes():
                raise ValueError(f"Committed {pdf.name} differs from this rebuild")
        if not args.check:
            OUT.mkdir(parents=True, exist_ok=True)
            for name in PAPERS:
                copyfile(folder / f"{name}.pdf", OUT / f"{name}.pdf")


if __name__ == "__main__":
    main()
