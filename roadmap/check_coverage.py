"""Check the BS17 ownership table and proof order against the generated target list."""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re

ROOT = "PerfectSchemeVDescent"
GS = "GeometricSatakeAndFusion"
# These sections have independent mathematical content even when no later
# theorem needs them. Keep this list in sync with "Scope and ownership".
SECTIONS = {
    ROOT: "0.1 0.2 1.1 1.2 1.3 1.4 1.5 1.6 1.7 1.8 1.9 2.1 2.1a 2.2 2.3 2.4 2.5 2.6 "
          "3.1 3.2 3.3 4.1 4.2 4.3 4.4 4.5 4.6 4.7",
    "PrismaticCohomology": "2.0a",
    "LocalFieldsRamificationPartII": "1.5a",
    "IntegralClosureOfIdealsAndReductionsPartII": "7.1",
    "ArcTopologyAndDescent": "1.1 1.3 1.4 1.4a 1.5 1.6 1.7 3.4 3.4a",
    "SchemeAndStackFoundations": "0.23 0.24 0.25 0.26",
    "EnhancedDerivedSheaves": "E1.6 E1.7 E1.8 E2.8 E2.8a E5-animation.2 E5-animation.3",
    "SchemeKTheoryOperations": "1.7 3.5 3.8 4.10 4.10a 4.11",
    "KTheoryLowDegrees": "14.1 14.2 14.3 14.4 14.5 14.6",
    GS: "0.16 0.17 0.18 0.19 0.20 0.20a 0.21 0.22 0.23 0.24 0.25 0.26 0.27 0.31 0.35 0.36",
    "K2SymbolsBrauer": "6.4 7.2 9.5 11.8",
    "AlgebraicKTheory": "5.1 5.2",
    "CrystallineCohomologyPartII": "0.3 1.1 1.2 1.3 1.4 1.5 1.6",
    "StableHomotopyKTheory": "4.1 4.24 4.25 4.26 5.18 5.19",
}


def read_graph(path):
    graph = {}
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.startswith("- ["):
            continue
        match = re.fullmatch(r"- \[.\] `([^`]+)` .*needs: ([^;)]+)(?:; .*)?\)", line)
        if not match or match[1] in graph:
            raise SystemExit(f"{path}:{number}: malformed or duplicate target")
        graph[match[1]] = set(match[2].split(", ")) - {"none"}
    required = {f"{area}.{s}" for area, ids in SECTIONS.items() for s in ids.split()}
    missing = (required.union(*graph.values())) - graph.keys()
    if missing:
        raise SystemExit("Missing targets: " + ", ".join(sorted(missing)))
    TopologicalSorter(graph).prepare()  # raises CycleError on a dependency loop
    return graph


def check_path(graph, target, required, excluded):
    seen = set()
    pending = [target]
    while pending:
        node = pending.pop()
        if node not in seen:
            seen.add(node)
            pending.extend(graph[node])
    if required - seen or excluded & seen:
        raise SystemExit(f"{target}: missing {sorted(required - seen)}, "
                         f"unexpected {sorted(excluded & seen)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", type=Path)
    graph = read_graph(parser.parse_args().targets)
    # §2.1 uses finite presentation over valuation rings and must not wait for the
    # flat-locus theorem of LocalFieldsRamificationPartII §1.5.
    check_path(graph, ROOT + ".2.1",
               {ROOT + ".1.7", ROOT + ".1.9", "ArcTopologyAndDescent.1.6",
                "LocalFieldsRamificationPartII.1.5a"},
               {ROOT + ".1.1", ROOT + ".2.1a", "ArcTopologyAndDescent.3.4a",
                "LocalFieldsRamificationPartII.1.5"})
    # The classical criteria cite the gluing, perfection and continuity arguments stated here.
    for section, used in (("1.4a", "1.2"), ("1.5", "1.4"), ("3.4a", "1.9")):
        check_path(graph, "ArcTopologyAndDescent." + section, {ROOT + "." + used}, set())
    check_path(graph, GS + ".0.27",
               {GS + ".0." + s for s in ("20a", "21", "22", "23", "24", "25", "26")},
               {GS + ".0.19"})
    print(f"BS17 ownership and proof order verified across {len(graph)} targets.")
