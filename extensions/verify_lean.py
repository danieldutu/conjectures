"""Recheck the Lean companions with a fresh module path and no network."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECTS = {
    "deletion": ("deletion/eighth", ["Construction", "Packing", "Groups", "Finite", "Upper", "Bounds", "Injection",
        "Selection", "Pump", "ScanData", "Scan", "Replay", "ScanProof", "Trace", "Stretch",
        "Stages", "Cases", "Boundary", "Optimal"]),
}


def check(project):
    path, modules = PROJECTS[project]
    directory = ROOT / path / "lean"
    version = subprocess.check_output(["lean", "--version"], cwd=directory, text=True)
    if "version 4.24.0," not in version:
        raise SystemExit("Use the Lean 4.24.0 release specified by lean-toolchain")
    print(project, version.strip(), flush=True)
    with tempfile.TemporaryDirectory(dir=os.getenv("SPUR_JOB_TMP")) as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        shutil.copyfile(directory / "lean-toolchain", Path(tmp) / "lean-toolchain")
        for module in modules:
            print("Checking", module, flush=True)
            file = module + ".lean"
            shutil.copyfile(directory / file, Path(tmp) / file)
            subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", "./" + file],
                           cwd=tmp, env=env, check=True)
    print("PASS", project, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", choices=[*PROJECTS, "all"], default="all")
    args = parser.parse_args()
    for name in PROJECTS if args.project == "all" else [args.project]:
        check(name)
