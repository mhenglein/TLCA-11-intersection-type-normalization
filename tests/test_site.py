from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import tempfile
import unittest
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("reader_site", ROOT / "scripts/site.py")
site = module_from_spec(spec)
spec.loader.exec_module(site)


class ReaderSiteTests(unittest.TestCase):
    def test_search_catalogue_and_downloads(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            site.build(root)
            home = (root / "index.html").read_text()
            proofs = (root / "proofs.html").read_text()
            records = json.loads((ROOT / "formal/audit.json").read_text())["declarations"]
            self.assertEqual(re.findall(r'<details id="([^"]+)"', proofs), [r["name"] for r in records])
            self.assertEqual(proofs.count(" data-standalone"), sum(r["standalone"] for r in records))
            for link in re.findall(r'(?:href|src)="([^"]+)"', home + proofs):
                if link.startswith(("https:", "data:")):
                    continue
                path, _, anchor = link.partition("#")
                if path:
                    self.assertTrue((root / path).is_file(), link)
                if anchor and not anchor.startswith("page="):
                    self.assertIn(f'id="{anchor}"', proofs, link)
            with ZipFile(root / "tlca11-latex.zip") as archive:
                self.assertIn("tlca11-latex.zip", home)
                self.assertEqual(archive.namelist(), list(site.MANUSCRIPTS))
                for file in site.MANUSCRIPTS:
                    self.assertEqual(archive.read(file), (ROOT / file).read_bytes())
            for file in site.PAPERS:
                self.assertEqual((root / file).read_bytes(), (ROOT / "output/pdf" / file).read_bytes())

    def test_archive_has_manuscript_inputs(self):
        files = set(site.MANUSCRIPTS)
        for pdf in site.PAPERS:
            tex = Path("paper", pdf).with_suffix(".tex")
            self.assertIn(str(tex), files)
            source = (ROOT / tex).read_text()
            self.assertIn(r"\documentclass[11pt,a4paper]{article}", source)
            self.assertIn(r"\usepackage{tlca11}", source)
            self.assertIn(r"\bibliography{references}", source)
        self.assertIn("paper/tlca11.sty", files)
        self.assertIn("sources/references.bib", files)
        for tex in (ROOT / "paper").glob("*.tex"):
            for name in re.findall(r"\\input\{([^}]+)\}", tex.read_text()):
                self.assertIn(str(Path("paper", name).with_suffix(".tex")), files)

    def test_wrong_declaration_or_stale_position_fails(self):
        item = {"name": "FrontierResearch.tlca11", "file": "formal/FrontierResearch/Identity.lean",
                "line": 99999, "type": "FiniteSafe E ↔ RestrictedTest E"}
        for audit in [[], [{"name": "other"}], [{"name": item["name"]}]]:
            with self.assertRaises(ValueError):
                list(site.statements([item], audit, ""))
