"""The numerical study of Part __ROMAN__. It writes results.json next to this file.

uv run python ../paper/study.py           # from numerics/: rewrite results.json
uv run python ../paper/study.py --check   # compare with the stored results
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

TARGET = Path(__file__).resolve().parent / "results.json"


def study() -> dict:
    return {}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="compare, do not write")
    results = study()
    if parser.parse_args().check:
        # Compare numbers to a relative tolerance once there are any: the last digits depend
        # on the processor.
        if json.loads(TARGET.read_text(encoding="utf-8")) != results:
            raise SystemExit("results.json does not match a fresh run")
        print("results.json matches a fresh run")
    else:
        TARGET.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        print(f"wrote {TARGET}")


if __name__ == "__main__":
    main()
