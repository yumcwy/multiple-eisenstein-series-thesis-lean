"""Recover label aliases and the locations of proofs from the numbered LaTeX edition."""
import argparse
import json
import re
from pathlib import Path

from index_thesis import index, masked

LABEL = re.compile(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{[^}]*\}.*?\}\{([\w.-]+)\}\{\}\}\s*$")
PROOF = re.compile(r"\\begin\{proof\}(?:\[Proof of \\cref\{([^}]+)\}\])?")


def locations(main):
    anchors = {}
    for text in (main.parent / "main.aux").read_text().splitlines():
        match = LABEL.match(text)
        if match:
            label, number, anchor = match.groups()
            anchors[label] = (number, anchor)
    aliases = {}
    proofs = {}
    equations = {}
    by_chapter = {}
    for row in index(main):
        if row[0] == "chapter":
            filename = row[2]
            by_chapter[filename] = []
        else:
            _, kind, number, line, label = row
            by_chapter[filename].append((line, label or f"{kind} {number}"))
            if label:
                for alias, value in anchors.items():
                    if value == anchors[label] and alias != label:
                        aliases[alias] = label
    for filename, items in by_chapter.items():
        source = masked((main.parent / "chapters" / filename).read_text())
        for match in PROOF.finditer(source):
            line = 1 + source.count("\n", 0, match.start())
            target = match[1] or next(label for start, label in reversed(items) if start < line)
            target = aliases.get(target, target)
            end = source.index(r"\end{proof}", match.end())
            proofs.setdefault(target, []).append([filename, line, 1 + source.count("\n", 0, end)])
    for label, (number, anchor) in anchors.items():
        if anchor.startswith("equation."):
            equations[label] = number
    return {"aliases": aliases, "proofs": proofs, "equations": equations}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("main", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(locations(args.main), indent=2, sort_keys=True) + "\n")
