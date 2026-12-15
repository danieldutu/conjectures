"""Rebuild every proof in isolation with Lean 4.24.0 and Python 3.9+."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Place Lean 4.24.0 on PATH")
    version = subprocess.check_output([lean, "--version"], cwd=HERE, text=True)
    print(version.strip(), flush=True)
    if "version 4.24.0," not in version:
        raise SystemExit("Use the release specified in lean-toolchain")
    with tempfile.TemporaryDirectory(dir=os.getenv("SPUR_JOB_TMP")) as tmp:
        work = Path(tmp)
        shutil.copyfile(HERE / "lean-toolchain", work / "lean-toolchain")
        subprocess.run([sys.executable, "-B", str(HERE / "generate.py")],
                       check=True, cwd=work)
        for mod in ("Pinwheel", "Cover", "Data", "Theorem"):
            print("Checking", mod, flush=True)
            name = mod + ".lean"
            shutil.copyfile(HERE / name, work / name)
            subprocess.run([lean, "-DwarningAsError=true", "-o", mod + ".olean",
                            "./" + name], check=True, cwd=work,
                           env=dict(os.environ, LEAN_PATH=str(work)))
    print("PASS: Pinwheel.universal and Pinwheel.unique_family")


if __name__ == "__main__":
    main()
