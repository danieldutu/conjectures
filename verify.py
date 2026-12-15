"""Reproduce the checked claims using Python 3.9+ without writing in the checkout."""
import argparse
import json
import re
import xml.etree.ElementTree as ET
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def run(script, *args):
    print(f"  {script} {' '.join(map(str, args))}".rstrip(), flush=True)
    job = subprocess.run([sys.executable, "-B", script, *args], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if job.returncode:
        print(job.stdout)
        raise SystemExit(job.returncode)
    if job.stdout.strip():
        print("    " + job.stdout.strip().splitlines()[-1], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="regenerate negative graphs and search tables")
    args = parser.parse_args()
    if not __debug__ or sys.version_info < (3, 9):
        raise SystemExit("Use Python 3.9+ with assertions enabled.")
    notes = [*ROOT.glob("*.md"), *ROOT.glob("[a-z]*/*.md")]
    notes.extend(ROOT.glob("extensions/*/*.md"))
    notes.extend(ROOT.glob("extensions/*/*/*.md"))
    for note in notes:
        if note.name == "AGENTS.md":
            continue
        for href in re.findall(r"\]\(([^)]+)\)", note.read_text()):
            if "://" not in href:
                assert (note.parent / href.split("#")[0]).exists(), (note, href)
    for figure in (ROOT / "figures").glob("*.svg"):
        ET.parse(figure)
    print("01   Pinwheel scheduling")
    run("checks/segments.py")
    run("checks/pinwheel.py")
    run("checks/frontier.py")
    run("pinwheel/test_pinwheel.py")
    run("pinwheel/verify.py", *(["--full"] if args.full else []))
    run("extensions/pinwheel/verify.py")
    run("extensions/pinwheel/weighted.py")
    run("extensions/pinwheel/cap36/check.py")
    run("extensions/pinwheel/cap36/review.py")
    run("extensions/pinwheel/seven_verify.py")
    run("extensions/pinwheel/cap81/check.py")
    run("extensions/pinwheel/cap81/lower.py")
    run("checks/followups.py")
    print("02   Single-deletion codes")
    run("checks/cutoff.py")
    run("deletion/test_deletion_search.py")
    run("deletion/deletion_check.py", "deletion/results.json")
    run("extensions/deletion/columns.py")
    run("extensions/deletion/crosscheck.py")
    run("extensions/deletion/small.py")
    run("extensions/deletion/sixth.py")
    run("extensions/deletion/cutoff7.py")
    run("extensions/deletion/cutoff7_literal.py")
    run("extensions/deletion/cutoff7_exit.py")
    run("extensions/deletion/eighth/check.py")
    print("03   Petersen subdivisions")
    run("petersen/test_petersen.py")
    run("checks/petersen.py")
    run("checks/fixed_base.py")
    run("extensions/petersen/trees.py")
    run("extensions/petersen/verify.py")
    run("extensions/petersen/positive.py")
    run("extensions/petersen/classification/small.py")
    run("extensions/petersen/classification/tree15.py")
    run("extensions/petersen/classification/balanced.py")
    run("extensions/petersen/classification/large.py")
    run("extensions/petersen/classification/odds.py")
    run("extensions/petersen/classification/derivatives.py")
    run("extensions/petersen/classification/identities/small.py")
    run("extensions/petersen/classification/identities/large.py")
    run("extensions/petersen/classification/identities/odds.py")
    run("extensions/petersen/classification/identities/balanced.py")
    run("extensions/petersen/classification/identities/derivatives.py")
    print("04   Seven-cycle walk inequality")
    run("seven/check.py")
    run("extensions/seven/blocks.py")
    run("extensions/seven/three/cube.py")
    run("extensions/seven/three/check.py")
    run("extensions/seven/three/independent.py")
    run("checks/presentation.py")
    if args.full:
        run("extensions/seven/three/packing.py")
        scratch = Path(tempfile.mkdtemp(prefix="conjectures-"))
        print("Recomputing tables in", scratch, flush=True)
        graph, codes = scratch / "graphs.json", scratch / "codes.json"
        run("petersen/search.py", "--output", graph)
        assert json.loads(graph.read_text()) == json.loads((ROOT / "petersen/results.json").read_text())
        recorded = json.loads((ROOT / "deletion/results.json").read_text())["results"]
        exact = {r["n"]: r["optimum"] for r in recorded if r["status"] == "proven"}
        assert set(range(4, 21)) <= set(exact)
        run("deletion/deletion_solve.py", "--ns", ",".join(map(str, sorted(exact))),
            "--delta-upto", "8", "--generic-node-limit", "80000", "--out", codes)
        fresh = json.loads(codes.read_text())["results"]
        assert fresh == recorded, "deletion results differ from the stored search"
        for generated in (codes, graph):
            generated.unlink()
        scratch.rmdir()
    print("All checks passed.")


if __name__ == "__main__":
    main()
