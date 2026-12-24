"""Keep the journal numbers, the printed entries and Appendix C in agreement."""
import argparse
from collections import Counter
from pathlib import Path
import json
import re
from check_statements import PRINCIPAL

ROOT = Path(__file__).resolve().parent
PATH = ROOT / "BJ2026-map.json"
RESULTS = {"Theorem", "Lemma", "Corollary", "Proposition"}
KINDS = {"Theorem": 12, "Corollary": 7, "Lemma": 10, "Proposition": 2,
         "Definition": 4, "Assumption": 3, "Hypothesis": 2, "Remark": 9, "Example": 18}
ENTRY = re.compile(r"\\entry\{([^}]+)\}\{([^}]+)\}\{([^}]+)\}\{(\d+)\}\{(.*)\}")
ROW = re.compile(r"\\(loc|also)\{([^}]+)\}\{([^}]+)\}\{([^}]+)\}\{(\d+)\}")


def title_text(title):
    return re.sub(r"\\texorpdfstring\{[^{}]*\}\{([^{}]*)\}", r"\1", title).replace(r"\'e", "é")


def margin_index(source, entries, anchors):
    """Match every mark to its Appendix C row. Account for every numbered display."""
    marks, rows, groups = [], [], []
    statuses, assignment = {}, {}
    table = current = owner = None
    labels = set()
    for n, line in enumerate(source.splitlines(), 1):
        mark = re.search(r"\\LeanMark(Display)?\{(\w+)\}\{(Covered|Defined)\}", line)
        if mark:
            key = ("eq." if mark[1] else "")+mark[2]
            assert key not in statuses, key
            marks.append(key)
            statuses[key] = mark[3]
            if not mark[1]:
                owner = key
                assert source.splitlines()[n].startswith(r"\entry{"+key+"}"), key
                entries[key].update(mark_status=mark[3], display_ids=[])
        for k in re.findall(r"\\label\{e:(\w+)\}", line):
            assert k not in labels
            labels.add(k)
            assignment[k] = owner
        if line.startswith(r"\proofpage{table"):
            table = anchors[line.split("{")[1].split("}")[0]]
        elif line.startswith(r"\sourceend"):
            assert current is None
            table = None
        elif line.startswith(r"\LeanRow{"):
            match = re.fullmatch(r"\\LeanRow\{(\w+)\}\{(.+)\}", line)
            assert match and table and current is None
            current = match[1]
            rows.append(current)
            e = entries[current]
            assert e["table_page"] == table
            e["table_scope_tex"] = match[2]
        elif line.startswith(r"\LeanDisplayRow{"):
            match = re.fullmatch(r"\\LeanDisplayRow\{(\w+)\}\{(.+?)\}\{(.+)\}", line)
            assert match and table and current is None, (n, line)
            k = match[1]
            current = "eq."+k
            rows.append(current)
            ids = re.findall(r"\\eqref\{e:(\w+)\}",match[2])
            assert ids[0] == k and len(ids) <= 2
            for key in ids:
                assert key in labels and key in assignment, key
                del assignment[key]
            groups.append(dict(id=k, display_ids=ids, mark_status=statuses[current],
                               table_page=table, table_pdf_page=table+1,
                               table_destination="lean."+current,
                               table_scope_tex=match[3], table_references=[]))
        elif line.startswith(r"\displayloc{"):
            match = re.fullmatch(r"\\displayloc\{(\w+)\}\{([^}]+)\}\{(\w+)\}\{(\d+)\}",line)
            assert match and current == "eq."+groups[-1]["id"], n
            k, name, stem, pos = match.groups()
            assert k in groups[-1]["display_ids"]
            groups[-1]["table_references"].append(dict(
                display_id=k, name="BJ2026."+name, file="BJ2026/"+stem+".lean", line=int(pos)))
        elif line.startswith((r"\loc{",r"\also{")):
            assert ROW.fullmatch(line)[2] == current
        elif line == r"\finishrow":
            assert current is not None
            current = None
    assert len(labels) == 135 and len(assignment) == 59
    assert marks == rows and len(rows) == 140 and len(groups) == 73
    assert all(group["table_references"] for group in groups)
    assert Counter(statuses.values()) == {"Covered": 118, "Defined": 22}
    for key, owner in assignment.items():
        assert owner in entries, key
        entries[owner]["display_ids"].append(key)
    return groups


def collect(source, original):
    """Only the editorial reading order and the journal metadata are retained."""
    entries, anchors = {}, {}
    page, table, active = 0, None, None
    rows = 0
    for n, line in enumerate(source.splitlines(), 1):
        if line.startswith(r"\section*{Disclosure}"):
            page = 1
        elif line.startswith(r"\section*{Introduction and main results}"):
            page = 2
        elif line.startswith(r"\section*{Contents}"):
            page = 3
        elif line == "% References":
            page += 1
            table = None
        elif re.match(r"^\\(?:chapterpage|subpage|contpage|proofpage)\{", line):
            page += 1
            match = re.match(r"^\\proofpage\{(table\d+)\}", line)
            table = match[1] if match else None
            if table:
                anchors[table] = page
                active = None
        elif line.startswith(r"\entry{"):
            m = ENTRY.fullmatch(line)
            assert m and not table, (n, line)
            key, kind, number, journal_page, title = m.groups()
            assert key not in entries, (n, key)
            entries[key] = dict(id=key, kind=kind, number=number, title=title_text(title),
                                journal_page=int(journal_page), journal_pdf_page=int(journal_page)-1909,
                                notes_page=page, notes_pdf_page=page+1, latex_line=n,
                                latex_label="bj:"+key, statement_destination="bj."+key,
                                table_destination="lean."+key, table_references=[])
        elif line.startswith((r"\loc{", r"\also{")):
            m = ROW.fullmatch(line)
            assert m and table, (n, line)
            op, key, name, stem, pos = m.groups()
            row = entries[key]
            if op == "loc":
                assert not row["table_references"], (key, n)
                row.update(table_section=table, table_page=page, table_pdf_page=page+1)
                active = key
            else:
                assert key == active, (key, n, active)
            ref = dict(name="BJ2026."+name, file="BJ2026/"+stem+".lean", line=int(pos))
            assert ref not in row["table_references"], (key, n, ref)
            row["table_references"].append(ref)
            rows += 1
    assert rows == 96 and anchors == {f"table{i}": 46+i for i in range(1,9)}, (anchors, rows)
    assert len(entries) == 67 and Counter(e["kind"] for e in entries.values()) == KINDS
    assert page == 59 and set(PRINCIPAL) == {k for k,v in entries.items() if v["kind"] in RESULTS}
    position = {k:i for i,k in enumerate(original["order"])}
    assert set(entries) == set(position) and len(entries) == len(original["order"])
    assert list(entries) == [o["id"] for o in original["entries"]]
    for old in original["entries"]:
        key = old["id"]
        row = entries[key]
        assert all(old[k] == row[k] for k in ("kind", "number", "journal_page", "title")), key
        assert row["table_references"], key
        if row["kind"] in RESULTS:
            row["declarations"] = ["BJ2026."+s for s in PRINCIPAL[key].split()]
            assert [r["name"] for r in row["table_references"]] == row["declarations"], key
        row["uses"] = keys = old["uses"]
        assert len(set(keys)) == len(keys) and all(position[k] < position[key] for k in keys), key
    groups = margin_index(source, entries, anchors)
    return dict(display_marks=groups, article=original["article"], article_doi=original["article_doi"],
                notes_tex="BJ2026.tex", notes_pdf="output/pdf/BJ2026.pdf", pdf_pages=page+1,
                scope="Stamp edition. Each entry links the journal, the statement and its row in Appendix C. "
                      "The 31 results also list their principal Lean declarations.",
                page_numbering=original["page_numbering"],
                uses="A suggested order for reading the numbered inputs and shared arguments. "
                     "Only some parts of a result may be used. The arrow from 6.1 to 7.5 refers "
                     "to the box calculation. The sign condition on the coefficient is specific to 6.1. "
                     "Lean checks the actual proof dependencies separately.",
                order=original["order"], entries=list(entries.values()))


def verify(index, source):
    if index != collect(source, index):
        raise SystemExit("BJ2026-map.json is stale. Run python3 check_concordance.py --write")
    coverage = json.loads((ROOT / "BJ2026-lean.json").read_text())
    assert coverage["results"] == {"proved": 31}
    assert len(coverage["entries"]) == len(index["entries"])
    for entry, record in zip(index["entries"], coverage["entries"]):
        key = entry["id"]
        assert (record["id"], record["notes"], record["journal"]) == (
            key, entry["notes_pdf_page"], entry["journal_page"]), key
        assert all(ref in record["references"] for ref in entry["table_references"]), key
        definition = entry["kind"] in {"Assumption", "Hypothesis", "Definition"}
        assert record["status"] == ("definition" if definition else "proved"), key
        assert entry["mark_status"] == ("Defined" if definition else "Covered"), key
    eqs = {e["id"]:e for e in json.loads((ROOT / "BJ2026-equations.json").read_text())["entries"]}
    for g in index["display_marks"]:
        for k in g["display_ids"]:
            assert g["mark_status"] == ("Defined" if eqs[k]["status"] == "definition" else "Covered"), k
            assert eqs[k]["pdf_page"] == eqs[g["id"]]["pdf_page"], k
        for ref in g["table_references"]:
            r = ref.copy()
            key = r.pop("display_id")
            assert r in eqs[key]["references"], key
    assert set(eqs) == {k for e in index["entries"]+index["display_marks"] for k in e["display_ids"]}
    print("Matched the 67 entries and 135 displays to 140 margin marks and rows in Appendix C.")
    print("The reading order is acyclic.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without Python optimization.")
    data = json.loads(PATH.read_text())
    source = (ROOT / "BJ2026.tex").read_text()
    if args.write:
        PATH.write_text(json.dumps(collect(source, data), ensure_ascii=False, indent=2)+"\n")
        print("Wrote BJ2026-map.json. Now regenerate the coverage and equation indexes.")
    else:
        verify(data, source)
