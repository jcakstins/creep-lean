"""Small helpers for writing the paper's text: paragraphs, lists and numbers."""

from __future__ import annotations

import math
import re

# A no-break space keeps the end-of-proof mark on the last line of the proof.
_END_OF_PROOF = "\u00a0$square$"


def _one_line(text: str) -> str:
    """`text` with single spaces between its words. A no-break space stays as it is, so
    that a number such as 10 000 is not divided between two lines."""
    return re.sub(r"[ \t\n]+", " ", text).strip(" ")


def text(*lines: str) -> str:
    """One paragraph from several source lines. An end-of-proof mark written inside it
    stays on the line of the word before it."""
    paragraph = " ".join(_one_line(line) for line in lines)
    return paragraph.replace(" $square$", _END_OF_PROOF)


def bullets(*items: str) -> str:
    return "\n".join("- " + _one_line(item) for item in items)


def steps(*items: str) -> str:
    """A numbered list."""
    return "\n".join(f"{index}. " + _one_line(item) for index, item in enumerate(items, 1))


def proof(*lines: str, head: str = "Proof.", end: bool = True) -> str:
    """The paragraph that opens a proof (or its core). It carries the end-of-proof mark
    unless `end` is false, which is for a proof that continues after a display equation
    and is then finished with `closing`."""
    opening = f"*{head}* " + text(*lines)
    return opening + _END_OF_PROOF if end else opening


def closing(*lines: str) -> str:
    """A paragraph that ends a proof, or one part of it, with the end-of-proof mark."""
    return text(*lines) + _END_OF_PROOF


def sig(value: float, digits: int = 3) -> str:
    """`value` rounded to `digits` significant figures, without an exponent: 0.4539 is
    "0.454" and 4771 is "4770"."""
    if value == 0:
        return "0"
    decimals = digits - 1 - math.floor(math.log10(abs(value)))
    return f"{round(value, decimals):.{max(decimals, 0)}f}"


def count(value: int) -> str:
    """A small count in words, as running text wants it: "six"."""
    words = ("no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten")
    return words[value] if 0 <= value < len(words) else f"{value}"


def percent_more(ratio: float) -> str:
    """A ratio such as 1.21 as the whole percentage it is above one: "21"."""
    return f"{100 * (ratio - 1):.0f}"


def percent_less(ratio: float) -> str:
    """A ratio such as 0.74 as the whole percentage it is below one: "26"."""
    return f"{100 * (1 - ratio):.0f}"


def hours(value: float) -> str:
    """A number of hours with a no-break space between thousands: "10 000"."""
    return f"{value:,.0f}".replace(",", "\u00a0")
