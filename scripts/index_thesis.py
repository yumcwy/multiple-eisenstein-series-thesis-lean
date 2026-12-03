"""Index the numbered mathematical environments of the active single-volume edition."""

import argparse
import collections
import hashlib
import re
from pathlib import Path

KINDS = (
    "mainthm maincor mainconj mainquestion definition theorem Ponepropdef "
    "lemma proposition corollary conjecture example question remark warning"
).split()
BEGIN = re.compile(r"\\begin\{(" + "|".join(KINDS) + r")\}")
LABEL = re.compile(r"\\label\{([^}]+)\}")
CHAPTER = re.compile(r"\\input\{(chapters/[^}]+)\}")
COMMENT = re.compile(r"(?<!\\)%[^\n]*")
COUNTER = {"mainthm": "Main theorem", "maincor": "Corollary",
           "mainconj": "Main conjecture", "mainquestion": "Question",
           "Ponepropdef": "Definition/proposition"}

def masked(source):
    return COMMENT.sub(lambda m: " " * len(m[0]), source)

def index(main):
    sources = CHAPTER.findall(masked(main.read_text()))
    if not sources:
        raise ValueError("No chapter inputs found")
    aux = (main.parent / "main.aux").read_text()
    numbers = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux))
    rows = []
    for ch, stem in enumerate(sources):
        path = (main.parent / stem).with_suffix(".tex")
        raw = path.read_bytes()
        src = masked(raw.decode("utf-8"))
        rows.append(("chapter", ch, path.name, hashlib.sha256(raw).hexdigest()))
        seq = collections.Counter()
        for match in BEGIN.finditer(src):
            kind = match[1]
            seq[kind if kind.startswith("main") else "main-counter"] += 1
            num = seq[kind if kind.startswith("main") else "main-counter"]
            number = f"{ch}.{num}" if ch else str(num)
            end = src.index(r"\end{" + kind + "}", match.end())
            labels = LABEL.findall(src, match.end(), end)
            # An environment may also contain numbered equations. Match
            # the theorem number and ignore labels attached to equations.
            label = next((s for s in labels if numbers.get(s) == number), None)
            if labels and label is None:
                # Some environments have no statement label at all.
                leading = re.match(r"\s*(?:\[[^\n]*?\])?\s*\\label\{([^}]+)\}",
                                   src[match.end():end])
                if leading:
                    raise ValueError(f"Stale numbering at {stem}:{leading[1]} (expected {number})")
            line = 1 + src.count("\n", 0, match.start())
            rows.append(("item", COUNTER.get(kind, kind.capitalize()), number, line, label))
    return rows

def render(rows):
    out = ["# Thesis statement index", "",
           "Source edition of 3 December 2026. Each row is a numbered environment. "
           "A line number refers to the chapter source named above the table. "
           "The digest identifies the precise revision. Proof coverage is recorded in [Coverage](coverage.md).",
           "", "Unnumbered assertions, displayed formulas, proof steps and paragraphs are outside the row count.", ""]
    for row in rows:
        if row[0] == "chapter":
            _, ch, name, digest = row
            heading = f"Chapter {ch}" if ch else "Introduction"
            out.extend([f"## {heading}", "", f"`{name}` · SHA-256 `{digest}`", "",
                        "| Kind | Number | Source line | Label |", "|---|---:|---:|---|"])
        else:
            _, kind, number, line, label = row
            out.append(f"| {kind} | {number} | {line} | " + (f"`{label}`" if label else "—") + " |")
    return "\n".join(out).replace("|\n## ", "|\n\n## ").rstrip() + "\n"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("main", type=Path, help="active main.tex, with matching main.aux")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(render(index(args.main)), encoding="utf-8")
