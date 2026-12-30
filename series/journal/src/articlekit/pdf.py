"""The PDF of an article, for reading and printing, without the remarks to the author."""

from __future__ import annotations

import re
import subprocess
import tempfile
from pathlib import Path

import typst

from .part import SERIES

PAGE = SERIES / "journal" / "page.typ"


def displayed(tex: str, place: int) -> str:
    """A displayed equation for the PDF, where the page counts the equations itself."""
    return f"$${tex}$$"


def write(text: str, bibliography: Path, target: Path) -> str:
    """Write the text as a PDF. Returns what pandoc remarked on."""
    text = re.sub(r"\{>>.+?<<\}", "", text, flags=re.S)
    text = re.sub(r"(artwork/fig-\d+)\.png", r"\1.pdf", text)
    text = re.sub(  # pandoc would put the caption of a table below it
        r"^: (\*\*Table \d+\.\*\* .+?)\n\n",
        "```{=typst}\n#table-caption[\n```\n\n\\1\n\n```{=typst}\n]\n```\n\n",
        text,
        flags=re.M | re.S,
    )
    made = subprocess.run(
        [
            "pandoc",
            "--from=markdown",
            "--to=typst-citations",
            "--wrap=none",
            f"--template={PAGE}",
            "--citeproc",
            f"--bibliography={bibliography}",
        ],
        input=text,
        capture_output=True,
        text=True,
        check=True,
    )
    folder = target.parent
    with tempfile.NamedTemporaryFile("w", suffix=".typ", dir=folder, encoding="utf-8") as page:
        page.write(made.stdout)
        page.flush()
        typst.compile(page.name, output=target, ignore_system_fonts=True)
    return made.stderr
