"""Asks Lean which axioms the theorems of each file use. Allowed: the three standard ones of Lean.

python3 axioms.py [file.lean ...]     without a file: every file that a page of the book names
"""

import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
SERIES = HERE.parents[1] / "series"
CHECK = """
open Lean in
run_cmd Elab.Command.liftCoreM <| show CoreM Unit from do
  let mut n : Nat := 0
  for (name, info) in (← getEnv).constants.map₂.toList do
    if info.isTheorem && !name.isInternal then
      n := n + 1
      for a in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          logInfo m!"AXIOM {a} in {name}"
  logInfo m!"THEOREMS {n}"
"""


def check(file: pathlib.Path) -> str:
    """One line for the file, with the number of theorems or what is wrong."""
    with tempfile.TemporaryDirectory() as folder:
        copy = pathlib.Path(folder) / file.name
        copy.write_text(file.read_text() + CHECK)
        run = subprocess.run(
            ["lake", "env", "lean", str(copy)], cwd=SERIES, capture_output=True, text=True
        )
    out = run.stdout + run.stderr
    bad = re.findall(r"AXIOM .*", out) + re.findall(r".*(?:error|sorry).*", out)
    count = re.search(r"THEOREMS (\d+)", out)
    if bad or run.returncode or not count:
        return f"{file.parent.name}/{file.name}: FAULT\n  " + "\n  ".join(bad or [out[-500:]])
    return f"{file.parent.name}/{file.name}: {count[1]} theorems, only the standard axioms"


def main() -> None:
    """Checks the files one after the other."""
    pages = "".join(p.read_text() for p in (HERE / "pages").glob("*.html"))
    named = sorted(set(re.findall(r'<lean file="([^"]+)"', pages)))
    files = [pathlib.Path(a).resolve() for a in sys.argv[1:]] or [HERE.parent / n for n in named]
    lines = []
    for f in files:
        lines.append(check(f))
        print(lines[-1], flush=True)
    sys.exit(any("FAULT" in x for x in lines))


if __name__ == "__main__":
    main()
