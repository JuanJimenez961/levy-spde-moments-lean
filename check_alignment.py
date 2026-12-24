"""Build or check the offline reader against the printed pages and compiled declarations."""
import argparse
from base64 import b64decode, b64encode
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_statements import read_types

ROOT = Path(__file__).resolve().parent
PDF = ROOT / "output/pdf/BJ2026.pdf"
OUT = ROOT / "CORRESPONDENCE.html"
TEMPLATE = ROOT / "alignment.template.html"


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def load(suffix):
    return json.loads((ROOT / ("BJ2026-" + suffix + ".json")).read_text(encoding="utf8"))


def content():
    guide = load("map")
    journal = {e["id"]: e for e in load("lean")["entries"]}
    eq = {e["id"]: e for e in load("equations")["entries"]}
    groups = guide["entries"] + guide["display_marks"]
    owner = {key: g for g in groups for key in g["display_ids"]}
    check(len(owner) == len(eq) == 135, "Incomplete equation index")
    objects, refs = [], {}

    def add(key, e, group, label, title, dest, page, line, is_eq):
        for ref in e["references"]:
            name = ref["name"]
            location = [ref["file"], ref["line"]]
            check(refs.setdefault(name, location) == location, "Inconsistent definition of " + name)
        preferred = [r["name"] for r in group["table_references"] if r.get("display_id") in (None, key)]
        names = [r["name"] for r in e["references"]]
        names.sort(key=lambda name: preferred.index(name) if name in preferred else len(preferred))
        info = journal.get(group["id"])
        objects.append(dict(id=key, label=label, title=title, dest=dest, page=page, line=line,
                            journal=info["journal"] if info else None, equation=is_eq,
                            status="Defined" if e["status"] == "definition" else "Covered",
                            table=group["table_pdf_page"], owner=info["label"] if info and is_eq else None,
                            scope=e["scope"], names=names, citations=[n for n in names if n in preferred]))

    for group in guide["entries"]:
        key = group["id"]
        e = journal[key]
        add(key, e, group, e["label"], e["title"], group["statement_destination"],
            group["notes_pdf_page"], group["latex_line"], False)
    for key, e in eq.items():
        add(key, e, owner[key], e["label"], "Formula " + e["label"], e["destination"],
            e["pdf_page"], e["tex_line"], True)
    objects.sort(key=lambda x: x["line"])
    check(len({r["id"] for r in objects}) == len(objects) == 202, "Missing or duplicate keys")
    names = sorted(refs)
    types = read_types(names)
    sources = {}
    for file, n in refs.values():
        if file not in sources:
            path = ROOT / file
            check(path.resolve().parent == ROOT / "BJ2026" and path.suffix == ".lean", file)
            sources[file] = path.read_text(encoding="utf8")
        check(0 < n <= len(sources[file].splitlines()), f"Missing line {n} in {file}")
    return dict(items=objects, types=types, refs=refs, sources=sources,
                doi=guide["article_doi"], pdfSha256=sha256(PDF.read_bytes()).hexdigest())


def locations(items):
    from pypdf import PdfReader
    pdf = PdfReader(PDF)
    loc = {}
    for item in items:
        d = pdf.named_destinations[item["dest"]]
        page = pdf.get_destination_page_number(d)
        check(page + 1 == item["page"], "PDF page mismatch for " + item["id"])
        height = float(pdf.pages[page].mediabox.height)
        top = round(100 * (1 - float(d.top) / height), 4)
        check(0 < top < 97, "Vertical position out of range")
        loc[item["id"]] = top
    return loc


def pages(numbers):
    """Generate portable grayscale facsimiles of the mathematical pages."""
    with TemporaryDirectory() as d:
        dest = str(Path(d) / "view")
        subprocess.run(["pdftoppm", "-f", str(min(numbers)), "-l", str(max(numbers)),
                        "-scale-to", "1740", "-gray", "-png", str(PDF), dest], check=True)
        return {str(n): b64encode(Path(f"{dest}-{n:02d}.png").read_bytes()).decode("ascii")
                for n in numbers}


def render(data):
    raw = json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    raw = raw.replace("<", r"\u003c").replace(">", r"\u003e").replace("&", r"\u0026")
    source = TEMPLATE.read_text(encoding="utf8")
    check(source.count("{{DATA}}") == 1, "Check HTML template")
    return source.replace("{{DATA}}", raw)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="Build the reader with pypdf and pdftoppm")
    p.add_argument("--pdf", action="store_true", help="Recompute the vertical position of each item")
    p.add_argument("--images", action="store_true", help="Also compare all pixels encoded by the local pdftoppm")
    args = p.parse_args()
    data = content()
    numbers = sorted({e["page"] for e in data["items"]})
    if args.write:
        data["locations"] = locations(data["items"])
        data["pages"] = pages(numbers)
        OUT.write_text(render(data), encoding="utf8")
    else:
        html = OUT.read_text(encoding="utf8")
        mark = '<script type="application/json" id="data">'
        old = json.loads(html.split(mark,1)[1].split("</script>",1)[0])
        data["locations"] = locations(data["items"]) if args.pdf or args.images else old["locations"]
        data["pages"] = pages(numbers) if args.images else old["pages"]
        check({str(n) for n in numbers} == set(data["pages"]), "Missing facsimile")
        check({e["id"] for e in data["items"]} == set(data["locations"]), "Missing vertical position")
        for n, value in data["pages"].items():
            image = b64decode(value, validate=True)
            check(image.startswith(b"\x89PNG\r\n\x1a\n") and 1740 == int.from_bytes(image[20:24],"big"),
                  "Check facsimile for page " + n)
        check(html == render(data), "Reader out of date. Run python3 check_alignment.py --write")
    print(f"Compared {len(data['items'])} entries and formulas with {len(data['types'])} compiled types, "
          f"{len(data['sources'])} source files and {len(numbers)} typeset pages.")


if __name__ == "__main__":
    main()
