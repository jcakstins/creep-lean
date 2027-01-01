"""Writes the constants of the drafts that the graphs use, for `Book.data("constants")`.
From drafts/textbook: python3 data/constants.py"""

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from common.constants import GAS, KELVIN  # noqa: E402

(HERE / "constants.json").write_text(json.dumps({"GAS": GAS, "KELVIN": KELVIN}) + "\n")
