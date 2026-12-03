"""Generate and verify the Lean entry points named after the thesis statements."""
import argparse
import collections
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RANK = ["pending", "partial", "corrected", "proved"]
ROW = re.compile(r"\| ([\w /]+) \| ([\d.]+) \| (\d+) \| (?:`([^`]+)`|—) \|")
SYMBOL = re.compile(r"[\w'.]+\Z")


def entries():
    locations = json.loads((ROOT / "docs/source-locations.json").read_text())
    inline = json.loads((ROOT / "docs/inline-proofs.json").read_text())
    targets = set(locations["proofs"]) | set(inline)
    fragments = collections.defaultdict(list)
    for path in sorted((ROOT / "verification-map").glob("*.json")):
        for label, data in json.loads(path.read_text()).items():
            key = locations["aliases"].get(label, label)
            if label in locations["equations"]:
                key = "Equation " + locations["equations"][label]
            if key in targets and data not in fragments[key]:
                fragments[key].append(data)
    rows = []
    for line in (ROOT / "docs/statements.md").read_text().splitlines():
        match = ROW.fullmatch(line)
        if match:
            kind, number, _, label = match.groups()
            key = label or f"{kind} {number}"
            if key in targets:
                rows.append((kind, number, key))
    missing = targets - {key for _, _, key in rows}
    if missing:
        raise ValueError(f"Labels absent from the source edition: {sorted(missing)}")
    result = []
    for kind, number, key in rows:
        chapter = "Chapter" + number.split(".")[0].zfill(2) if "." in number else "Introduction"
        directory = Path("Verification") / chapter
        if chapter == "Introduction" or kind == "Equation":
            directory /= kind.title().replace(" ", "").replace("/", "")
        details = fragments.get(key, [])
        status = max((d["status"] for d in details), key=RANK.index, default="pending")
        scope = " ".join(dict.fromkeys(d["scope"] for d in details))
        decls = list(dict.fromkeys(n for d in details for n in d["declarations"]))
        if any(not SYMBOL.fullmatch(n) for n in decls) or (status != "pending" and not decls):
            raise ValueError(f"Invalid declaration list for {key}")
        result.append(dict(kind=kind, number=number, key=key, status=status, scope=scope,
                           declarations=decls, path=directory / (number + ".lean"),
                           proofs=locations["proofs"].get(key, []) + inline.get(key, []), inline=key in inline))
    if len({r["path"] for r in result}) != len(result):
        raise ValueError("Verification filenames are ambiguous.")
    return result


def lean_file(row):
    title = f"{row['kind']} {row['number']}"
    status = row["status"]
    text = ["import Thesis" if row["declarations"] else "import Lean", "",
            f"/-! {title} · {status}", "", "Manuscript proof: " + ", ".join(f"{f}, lines {a}–{b}" for f, a, b in row["proofs"]), "", row["scope"] or "Proof in Lean is outstanding.", "-/", ""]
    for name in row["declarations"]:
        text.extend([f"#check {name}", f"#print axioms {name}"])
    if status == "corrected":
        text += ["", f'run_cmd Lean.logInfo "{title}: the corrected formulation is verified."']
    if status == "partial":
        text += ["", "run_cmd do", '  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do',
                 f'    throwError "{title} is partial. See docs/verification.md for the proved components."']
    if status == "pending":
        text += [f'run_cmd Lean.logError "{title} is pending. This entry has no Lean proof yet."']
    return "\n".join(text).rstrip() + "\n"


def catalogue(rows):
    counts = collections.Counter(r["status"] for r in rows)
    explicit = sum(not r["inline"] for r in rows)
    out = ["# Verification of the manuscript proofs", "",
           f"The {len(rows)} entries locate all {explicit} explicit proofs and {len(rows)-explicit} additional arguments in the text. " +
           ", ".join(f"{counts[s]} {s}" for s in reversed(RANK)) + ".",
           "", "Each link opens the file named after the printed item. The line ranges identify the author's argument "
           "in the chapter files in the [edition index](statements.md). A proof deferred to another chapter retains the number of its original statement. "
           "An inline argument uses the number of the item to which it belongs.",
           "", "**Proved** means the listed declarations establish the argument. **Corrected** verifies the"
           " specified repair of the argument. **Partial** identifies the verified steps. **Pending** means that the"
           " written proof still needs a Lean implementation. Definitions and cited results can serve as inputs. "
           "A check of the conclusion by another route does not establish these proof steps. See the [instructions](../README.md)."]
    for ch in sorted({r["path"].parts[1] for r in rows}):
        out.extend(["", f"## {ch.replace('Chapter0', 'Chapter ')}", "",
                    "| Item and verification file | Status | Manuscript proof | Checked scope |",
                    "|---|---|---|---|"])
        for r in rows:
            if r["path"].parts[1] == ch:
                pos = ", ".join(f"`{f}:{a}–{b}`" for f, a, b in r["proofs"]) or "—"
                scope = r["scope"].replace("|", "\\|") or "—"
                out.append(f"| [{r['kind']} {r['number']}](../{r['path'].as_posix()}) | {r['status']} | {pos} | {scope} |")
    return "\n".join(out) + "\n"


def generated(rows, write):
    files = {r["path"]: lean_file(r) for r in rows}
    files[Path("docs/verification.md")] = catalogue(rows)
    extra = {p.relative_to(ROOT) for p in (ROOT / "Verification").rglob("*.lean")} - set(files)
    if extra:
        raise SystemExit(f"Obsolete verification files: {sorted(map(str, extra))}")
    for path, content in files.items():
        path = ROOT / path
        if write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        elif not path.is_file() or path.read_text() != content:
            raise SystemExit(f"Regenerate {path.relative_to(ROOT)} with --write")


def available(rows):
    # Use the commands in the numbered files, running a single Lean process for the edition.
    lines = dict.fromkeys(line for r in rows for line in (ROOT / r["path"]).read_text().splitlines()
                          if line.startswith(("#check ", "#print axioms ")))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "NumberedProofs.lean"
        path.write_text("import Thesis\n" + "\n".join(lines) + "\n")
        subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", str(path)], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="regenerate all numbered files and the catalogue")
    group.add_argument("--check", action="store_true", help="check every generated file against its source map")
    group.add_argument("--available", action="store_true", help="also run Lean on every available declaration")
    group.add_argument("--complete", action="store_true", help="also require every indexed written proof to be complete")
    args = parser.parse_args()
    items = entries()
    generated(items, args.write)
    if args.available or args.complete:
        available(items)
    if args.complete:
        gaps = [x for x in items if x["status"] != "proved"]
        if gaps:
            raise SystemExit(f"{len(gaps)} indexed manuscript arguments still have corrections or proof obligations.")
    print(f"{len(items)} numbered files; {sum(not x['inline'] for x in items)} explicit proof environments indexed.")
