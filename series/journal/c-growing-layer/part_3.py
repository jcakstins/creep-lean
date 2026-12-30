"""What the article takes from the technical paper on the carburised specimen (cakstins2026c): the
size of the strain difference for the specimens of published tests."""

from __future__ import annotations

from paperkit import Context, sig

from facts import facts

SMALLEST_CRACKED = 0.19  # % creep strain, High Mn, 3000 h at 600 °C, 200 MPa


def numbers(paper: Context) -> dict[str, str]:
    f = facts(paper)
    assert min(f.more) < SMALLEST_CRACKED < max(f.more), "the text says of the same order"
    return {
        "more_low": sig(min(f.more), 2),
        "more_high": sig(max(f.more), 2),
        "above": str(len(f.more)),
        "cases": str(f.cases),
    }
