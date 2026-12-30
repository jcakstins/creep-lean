"""The figures of an article, as files."""

from __future__ import annotations

import csv
from pathlib import Path


def check_without_colour(fig) -> None:
    """Stop if two series of a graph differ in nothing but colour, shade or width. A drawing
    without a scale on either axis is a sketch and not a graph."""
    for ax in fig.axes:
        if not ax.axison or not (len(ax.get_xticks()) or len(ax.get_yticks())):
            continue
        seen = [
            (
                line.get_linestyle() if len(line.get_xdata()) > 1 else "one point",
                line.get_marker(),
                line.get_markerfacecolor() == "white",
            )
            for line in ax.lines
        ]
        if len(set(seen)) != len(seen):
            raise SystemExit(f"told apart by colour only: {seen}")


def save(name: str, drawn: object, artwork: Path) -> None:
    """Write a figure as PDF for the journal and as PNG for the Word file. `drawn` is the figure, or
    the figure and the rows of its data file, the heads of the columns first."""
    fig, rows = drawn if isinstance(drawn, tuple) else (drawn, None)
    artwork.mkdir(exist_ok=True)
    fig.savefig(artwork / f"{name}.pdf", metadata={"CreationDate": None})
    fig.savefig(artwork / f"{name}.png", dpi=300)
    if rows:
        with (artwork / f"{name}.csv").open("w", newline="", encoding="utf-8") as file:
            csv.writer(file, lineterminator="\n").writerows(rows)
