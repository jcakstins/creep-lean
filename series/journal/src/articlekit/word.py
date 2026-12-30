"""The Word file of an article: a plain manuscript with the remarks to the author in the margin."""

from __future__ import annotations

import os
import re
import subprocess
import tempfile
import zipfile
from datetime import datetime
from itertools import count
from pathlib import Path

import docx
from docx.oxml.ns import qn
from docx.shared import Cm, Pt, RGBColor

WRITTEN = "2026-12-30T00:00:00Z"  # the date of the remarks and of the file: a build repeats
EPOCH = str(int(datetime.fromisoformat(WRITTEN).timestamp()))


def beside_its_number(tex: str, place: int) -> str:
    """A displayed equation for Word: a row of two cells."""
    return f"|  |  |\n|:{'-' * 90}:|{'-' * 9}:|\n| $${tex}$$ | ({place}) |"


def write(text: str, bibliography: Path, target: Path) -> str:
    """Write the text as a Word file. Returns what pandoc remarked on.

    The names of the files that pandoc reads stand in the Word file, so that they are given without
    their folders, of which one is new for each build. pandoc looks for them beside the bibliography
    first, since the folder of the article can have a list of sources with the same name."""
    with tempfile.TemporaryDirectory() as folder:
        styles = Path(folder) / "styles.docx"
        _look(styles)
        _same_times(styles)
        return subprocess.run(
            [
                "pandoc",
                "--from=markdown",
                "--citeproc",
                f"--bibliography={bibliography.name}",
                f"--reference-doc={styles}",
                f"--resource-path={os.pathsep.join(('.', str(target.parent)))}",
                "--columns=1",
                f"--output={target}",
            ],
            input=_with_comments(text),
            text=True,
            cwd=bibliography.parent,
            check=True,
            stderr=subprocess.PIPE,
            env=os.environ | {"SOURCE_DATE_EPOCH": EPOCH},
        ).stderr


def _same_times(path: Path) -> None:
    """Give the parts of a Word file the date of the remarks, which pandoc copies."""
    with zipfile.ZipFile(path) as made:
        parts = {name: made.read(name) for name in made.namelist()}
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as written:
        for name, part in parts.items():
            written.writestr(
                zipfile.ZipInfo(name, datetime.fromisoformat(WRITTEN).timetuple()[:6]), part
            )


def _with_comments(text: str) -> str:
    """The text with each {>>remark<<} as a comment that Word shows in the margin."""
    places = count()

    def comment(found: re.Match) -> str:
        mark = f'id="{next(places)}"'
        when = f'author="Claude" date="{WRITTEN}"'
        return f"[{found[1]}]{{.comment-start {mark} {when}}}[]{{.comment-end {mark}}}"

    return re.sub(r"\{>>(.+?)<<\}", comment, text, flags=re.S)


def _look(path: Path) -> None:
    """Write the document whose styles pandoc takes."""
    path.write_bytes(
        subprocess.run(
            ["pandoc", "--print-default-data-file=reference.docx"], capture_output=True, check=True
        ).stdout
    )
    document = docx.Document(path)
    section = document.sections[0]
    section.page_width, section.page_height = Cm(21.0), Cm(29.7)
    section.left_margin = section.right_margin = section.top_margin = section.bottom_margin = Cm(
        2.5
    )
    section.header_distance = section.footer_distance = Cm(1.25)
    section.gutter = Cm(0)
    styles = {style.style_id: style for style in document.styles}
    sizes = {"Normal": 12, "BodyText": 12, "FirstParagraph": 12, "Compact": 10}
    sizes |= {"Title": 18, "Subtitle": 11, "Heading1": 14, "Heading2": 12, "ImageCaption": 10}
    sizes |= {"Bibliography": 11}
    for name, size in sizes.items():
        font = styles[name].font
        font.name = "Times New Roman"
        fonts = styles[name].element.rPr.rFonts
        for theme in ("asciiTheme", "hAnsiTheme", "eastAsiaTheme", "cstheme"):
            fonts.attrib.pop(qn(f"w:{theme}"), None)
        font.size = Pt(size)
        font.color.rgb = RGBColor(0, 0, 0)
    for name in ("Heading1", "Heading2"):
        styles[name].font.bold = True
        spacing = styles[name].paragraph_format
        spacing.space_before, spacing.space_after = Pt(18), Pt(6)
        spacing.keep_with_next = True
    document.save(path)
