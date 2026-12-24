"""Check the local Lean project and the concordance with the manuscript."""
import argparse
from collections import Counter, defaultdict
from check_concordance import verify as check_concordance
import json
import logging
import os
from pathlib import Path
import re
import subprocess
import sys
import unicodedata

ROOT = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(cmd, capture=False):
    proc = subprocess.run(cmd, cwd=ROOT, text=True,
                          stdout=subprocess.PIPE if capture else None)
    if proc.returncode:
        if proc.stdout:
            print(proc.stdout, end="")
        raise SystemExit(f"Failed to run {' '.join(map(str, cmd))}")
    return proc.stdout


def read_json(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def check_packages(manifest):
    direct = set()
    for pkg in manifest["packages"]:
        key = pkg["name"]
        directory = ROOT / manifest["packagesDir"] / key
        require((directory / ".git").exists(), f"No Git metadata for package {key}")
        commit = run(["git", "--no-optional-locks", "-C", directory, "rev-parse", "HEAD"], True).strip()
        require(commit == pkg["rev"], f"Different checkout for {key} at {commit}")
        if not pkg["inherited"]:
            direct.add(key)
            require(pkg["rev"] == pkg["inputRev"], f"Unpinned direct package {key}")
            changes = run(["git", "--no-optional-locks", "-C", directory, "status", "--porcelain",
                           "--untracked-files=no"], True)
            require(not changes, f"Modified source in the local copy of {key}\n{changes}")
    require(direct == {"LevyIntegration", "LevySHE", "WavePLC"}, "Unexpected direct dependencies")
    print(f"Checked {len(manifest['packages'])} revisions and the tracked files in all three direct dependencies.")


def check_sources():
    modules = list((ROOT / "BJ2026").rglob("*.lean"))
    blocked = re.compile(r"(?m)^\s*(?:(?:private|public)\s+)?(?:axiom|opaque|unsafe|partial)\s"
                         r"|\b(?:sorry|admit|sorryAx|native_decide|implemented_by|run_tac|run_cmd)\b"
                         r"|set_option\s+debug\.skipKernelTC\b")
    for file in [ROOT / "BJ2026.lean", *modules]:
        source = file.read_text()
        match = blocked.search(source)
        if match:
            line = source[:match.start()].count("\n") + 1
            raise SystemExit(f"Review {file.name} line {line} ({match[0].strip()})")
    report = run(["lake", "env", "lean", "Audit.lean"], True)
    summary = re.search(r"(?m)^Checked (\d+) declarations in (\d+) local modules\..*$", report)
    require(summary is not None, "Missing Lean axiom report")
    require(int(summary[2]) == len(modules), "Mismatch between audited and local module counts")
    print(summary[0])
    counts = tuple(map(int, re.findall(r"\d+", summary[0])))
    require(counts == (7540, 524, 4621), "Check the declaration counts in the verification record")


def read_aux(path, index, source):
    labels = {}
    pattern = r"(?m)^\\newlabel\{([\w:]+)\}\{\{([^}]*)\}\{(\d+)\}\{.*?\}\{([^{}]+)\}\{\}\}"
    for key, num, page, dest in re.findall(pattern, path.read_text()):
        require(key not in labels, f"Duplicate label {key}")
        labels[key] = (num, int(page), dest)
    kinds = Counter(key.split(":")[0] for key in labels)
    require(kinds == dict(e=135, bj=67, aux=3, sec=41), f"Check LaTeX labels {kinds}")
    for key in re.findall(r"\\(?:eqref|ref\*?|pageref\*?|label)\{([\w:]+)\}", source):
        require(key in labels, f"Missing LaTeX label {key}")
    for e in index["entries"]:
        label = e["latex_label"]
        require(labels[label][:2] == (e["number"], e["notes_page"]), f"Check reference {label}")
        key = "sec:" + e["table_section"]
        require(labels[key][1] == e["table_page"], f"Check Appendix C reference {key}")
    print(f"Checked {len(labels)} named LaTeX references.")
    return labels


def check_marks_and_rows(pdf, index, equations):
    """Read the actual journal numbers and status words in both directions."""
    expected = defaultdict(list)
    tab = defaultdict(list)
    for e in index["entries"]:
        expected[e["notes_pdf_page"]].append((e["latex_line"], str(e["journal_page"]), e["mark_status"]))
        tab[e["table_pdf_page"]].append((e["latex_line"],e["kind"]+e["number"],e["mark_status"]))
    for g in index["display_marks"]:
        e = equations[g["id"]]
        expected[e["pdf_page"]].append((e["tex_line"], "", g["mark_status"]))
        number = ",".join(equations[key]["label"] for key in g["display_ids"])
        tab[g["table_pdf_page"]].append((e["tex_line"],number,g["mark_status"]))
    pattern = r"(?:p\.(\d{4}))?Lean(Covered|Defined)"
    for n, rows in expected.items():
        content = "".join(pdf.pages[n-1].extract_text().split())
        stamps = re.findall(pattern, content)
        require(stamps == [(journal, status) for _, journal, status in sorted(rows)],
                f"Check margin text on PDF page {n} {stamps}")
    for n, rows in tab.items():
        content = "".join(pdf.pages[n-1].extract_text().split())
        for _, number, status in sorted(rows):
            check = number+status
            require(check in content, f"Check printed row {number} on PDF page {n}")
            content = content.split(check,1)[1]
    print("Matched all printed journal numbers and status words to the rows in Appendix C.")


def check_pdf(index, source, labels):
    from pypdf import PdfReader
    pdf = PdfReader(ROOT / index["notes_pdf"])
    require(pdf.page_labels == ["A", *map(str, range(1, index["pdf_pages"]))], "Check the cover and printed page numbers")
    dests = {k: pdf.get_destination_page_number(v)+1 for k, v in pdf.named_destinations.items()}
    require(all(1 <= n <= index["pdf_pages"] for n in dests.values()), "Missing destination in the notes")
    outline = {}

    def visit(nodes):
        for v in nodes:
            if isinstance(v, list):
                visit(v)
            else:
                page = pdf.get_destination_page_number(v) + 1
                require(1 <= page <= index["pdf_pages"] and v.title not in outline, f"Check bookmark {v.title}")
                outline[v.title] = page

    visit(pdf.outline)
    links = defaultdict(list)
    rectangles = defaultdict(list)
    uris = set()
    fonts = set()
    for n, page in enumerate(pdf.pages, 1):
        w, h = map(float, (page.mediabox.width, page.mediabox.height))
        require(abs(w-595.28) < .1 and abs(h-841.89) < .1, f"Check size of PDF page {n}")
        for font in page["/Resources"]["/Font"].values():
            info = font.get_object()
            fd = info["/FontDescriptor"]
            require(any(k in fd for k in ("/FontFile", "/FontFile2", "/FontFile3")),
                    f'Font missing from PDF page {n}')
            fonts.add(info["/BaseFont"])
        for annot in page.get("/Annots", []):
            obj = annot.get_object()
            rect = obj["/Rect"]
            require(obj["/Subtype"] == "/Link" and 0 <= rect[0] <= rect[2] <= w
                    and 0 <= rect[1] <= rect[3] <= h, f"Invalid link on PDF page {n}")
            action = obj["/A"]
            if action["/S"] == "/GoTo":
                dest = action["/D"]
                require(dest in dests, f"Broken link to {dest} on PDF page {n}")
                links[n].append(dest)
                if dest.startswith("lean."):
                    require(18 < rect[0] < rect[2] < 69 and 58 < rect[1] < rect[3] < 785,
                            f"Check left margin position of {dest} on page {n}")
                    rectangles[(n, dest)].append(tuple(map(float, rect)))
            else:
                require(action["/S"] == "/URI" and action["/URI"].startswith("https://"),
                        f"Unexpected link on PDF page {n}")
                uris.add(action["/URI"])
    require(f"https://doi.org/{index['article_doi']}" in uris, "Missing DOI link")
    for pkg in read_json("lake-manifest.json")["packages"]:
        if not pkg["inherited"]:
            url = pkg["url"].removesuffix(".git") + "/tree/" + pkg["rev"]
            require(url in uris, f"Missing link to the pinned revision of {pkg['name']}")
    for key, (_, n, dest) in labels.items():
        require(dests.get(dest) == n+1, f"Check compiled position of {key}")
    if labels:
        for key in re.findall(r"(?m)^\\(?:guide|subguide)\{([^}]+)\}", source):
            require(labels["sec:"+key][2] in links[4], f"Missing contents link to {key}")
    for e in index["entries"]:
        name = f"{e['kind']} {e['number']}. {e['title']}"
        page, other = e["notes_pdf_page"], e["table_pdf_page"]
        table, target = e["table_destination"], e["statement_destination"]
        require(outline.get(name) == dests.get(target) == page and dests.get(table) == other,
                f"Unresolved destination for {name}")
        require(links[page].count(table) == 3 and target in links[other], f"Broken round trip for {name}")
    equations = {r["id"]: r for r in read_json("BJ2026-equations.json")["entries"]}
    check_marks_and_rows(pdf, index, equations)
    for e in index["display_marks"]:
        page = equations[e["id"]]["pdf_page"]
        other, table = e["table_pdf_page"], e["table_destination"]
        require(dests.get(table) == other and links[page].count(table) == 2, f"Check mark for {table}")
        for k in e["display_ids"]:
            target = equations[k]["destination"]
            require(dests.get(target) == page and target in links[other], f"Check return to {target}")
    require(len(rectangles) == 140, "Check the number of marks")
    limits = defaultdict(list)
    for (n, name), boxes in rectangles.items():
        require(len(boxes) == (2 if name.startswith("lean.eq.") else 3), f"Incomplete mark at {name}")
        require(len({round(b[2]) for b in boxes}) == 1, f"Check the right edge of {name}")
        centers = [(b[1]+b[3])/2 for b in boxes]
        require(all(6.5 < top-bottom < 11 for top,bottom in zip(centers, centers[1:])),
                f"Check vertical spacing of {name}")
        limits[n].append((min(r[1] for r in boxes), max(r[3] for r in boxes), name))
    for n, rows in limits.items():
        rows.sort()
        for a, b in zip(rows, rows[1:]):
            require(b[0]-a[1] >= 3, f"Margin marks too close on page {n} at {a[2]} and {b[2]}")
    total = sum(map(len, links.values()))
    require(len(outline) == 109 and total >= 2*len(index["entries"]),
            "Check the number of bookmarks and links")
    print(f"Checked {len(pdf.pages)} PDF pages, {len(dests)} destinations, {total} internal links, "
          f"{len(outline)} bookmarks and {len(fonts)} embedded fonts.")
    print("Checked the positions and two-way links of all 140 margin marks and 143 return links.")


def check_ranges(source):
    """Validate the printed line numbers as well as the tables of declarations."""
    body = source.split("% Appendix C", 1)[1].split("% References", 1)[0]
    refs = re.findall(r"\\src\{([A-Za-z0-9]+)\}\{([0-9, -]+)\}", body)
    refs.extend(re.findall(r"\\code\{([\w/]+)\.lean\},\s*(?:lines?\s*[~ ]?)?(\d+(?:--\d+)?)", body))
    for file, loc in refs:
        if file in ("Noise", "Variance/Energy"):
            directory = ROOT / ".lake/packages/LevyIntegration/LevyIntegration"
        elif file in ("LeanChecker", "Lean/Replay"):
            directory = Path(run(["lake", "env", "lean", "--print-prefix"], True).strip()) / "src/lean"
        else:
            directory = ROOT / "BJ2026"
        lines = (directory / (file+".lean")).read_text().splitlines()
        for rg in loc.split(","):
            parts = [int(t) for t in rg.split("--")]
            require(1 <= parts[0] <= parts[-1] <= len(lines), f"Check {file}.lean at {rg}")
    require(len(refs) >= 35, "Missing Appendix C references")
    print(f"Checked the bounds of {len(refs)} source citations in Appendix C.")


def check_journal(path, index):
    from pypdf import PdfReader
    # pypdf can warn about a missing optional font parser for each page.
    class FontNotice(logging.Filter):
        def filter(self, record):
            return not record.getMessage().startswith("fontTools is required to fully parse")

    logger = logging.getLogger("pypdf._cmap")
    logger.addFilter(FontNotice())
    pdf = PdfReader(path)
    require(len(pdf.pages) == 60, "Expected the 60-page journal edition")
    pages = ["".join(unicodedata.normalize("NFKC", p.extract_text()).split()) for p in pdf.pages]
    require(index["article_doi"] in pages[0], "The first page does not identify the expected article")
    for e in index["entries"]:
        name = e["kind"] + e["number"]
        page = pages[e["journal_pdf_page"]-1]
        require(re.search(re.escape(name) + r"(?!\d)", page),
                f"Cannot locate {name} on journal page {e['journal_page']}")
    print("Located all 67 entry numbers on the cited pages of the journal PDF.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Submit the four libraries to the kernel again")
    parser.add_argument("--fresh", action="store_true", help="Replay all imports from an empty kernel environment")
    parser.add_argument("--pdf", action="store_true", help="Check the typeset notes with pypdf")
    parser.add_argument("--aux", type=Path, help="Verify references against a matching BJ2026.aux file")
    parser.add_argument("--journal", type=Path, help="Verify numbers and pages in the journal PDF with pypdf")
    args = parser.parse_args()
    require(__debug__ and not os.getenv("PYTHONOPTIMIZE", "").strip("0"),
            "Run with Python assertions enabled")
    if args.pdf or args.journal:
        try:
            import pypdf
        except ImportError:
            raise SystemExit("The optional PDF checks require pypdf.") from None
    sys.stdout.reconfigure(line_buffering=True)
    source = (ROOT / "BJ2026.tex").read_text()
    index = read_json("BJ2026-map.json")
    check_concordance(index, source)
    labels = read_aux(args.aux, index, source) if args.aux else {}
    if args.pdf:
        check_pdf(index, source, labels)
    if args.journal:
        check_journal(args.journal, index)
    run([sys.executable, "check_coverage.py"])
    cmd = [sys.executable, "check_equations.py"]
    if args.pdf:
        cmd.append("--pdf")
    if args.aux:
        cmd.extend(["--aux", args.aux.resolve()])
    run(cmd)
    manifest = read_json("lake-manifest.json")
    run(["lake", "build"])
    require(manifest == read_json("lake-manifest.json"), "Lake changed the dependency manifest")
    check_packages(manifest)
    check_ranges(source)
    check_sources()
    run(["lake", "env", "lean", "CheckIndex.lean"])
    run([sys.executable, "check_statements.py"])
    run([sys.executable, "check_alignment.py"] + (["--pdf"] if args.pdf else []))
    if args.replay:
        replay = run(["lake", "env", "lean", "--run", "Replay.lean"], True)
        print(replay, end="")
        require([int(n) for n in re.findall(r"\d+", replay)] == [7533, 1987, 9520, 676, 8, 7],
                "Check the replay counts in the verification record")
    if args.fresh:
        run(["lake", "env", "leanchecker", "--fresh", "--verbose", "BJ2026"])
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
