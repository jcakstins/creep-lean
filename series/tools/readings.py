"""Readings of a whole paper, scored: does a reader find errors that are known to be there?

    python3 tools/readings.py                      # every paper: what keeps it from being finished
    python3 tools/readings.py 8 --sheet DIR        # the text for a new reader, with errors planted
    python3 tools/readings.py 8 --score REPORT ... # what one or two readers of that sheet found
    python3 tools/readings.py 8 --record REPORT    # keep the reading, its findings as open faults
    python3 tools/readings.py 8 --recheck REPORT   # changed passages were read again
    python3 tools/readings.py 8 --approve NAME     # the author approves the advice to assessors

"A reader found nothing" says something only if we know what that reader misses. So some faults
of the past, which are repaired, are put back into a copy of the text. A reader who does not find
80 % of them has not read well enough, and the reading does not count. When two readers report on
the same sheet, the overlap of what they found gives an estimate of what neither of them found.

`faults.toml` holds every fault that a reader reported, in the words of the printed text:

    [[fault]]
    found = "2026-12-28 by referee 1a"
    was = "For Norton creep the damage of a dwell is bounded."
    why = "Lean has no primary load: at 300 MPa with 150 MPa held, 0.133 against a bound of 0.082"
    verdict = "repaired"             # or "open", or "rejected" with the reason under `because`
    now = "For Norton creep without a primary load, the damage of a dwell is bounded."

The words of a repaired fault may not come back: this tool looks for them.

`readings.toml` is written by this tool. It holds the readings, a seal for every passage as it was
last read, and the approval. A paper is finished when

  - no fault is open, and no repaired one is back;
  - every passage has been read as it stands;
  - the last two readings passed, and neither found anything substantial. What it found and what
    was rejected afterwards, with a reason, does not count;
  - its author approved the advice to assessors as it is worded now.

A report is a TOML file: `reader = "..."`, `everything_read = true`, and for each finding a
`[[finding]]` with `quote` (the words of the sheet, exactly, one or two sentences), `severity`
("substantial" or "minor"), `why`, and `now` (the words that would be right).

The key to a sheet is written beside its folder, as `DIR.key.toml`. A reader gets the folder only.

Standard library only, so it runs with any Python from 3.11.
"""

import argparse
import datetime
import hashlib
import json
import random
import re
import sys
import tomllib
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field
from pathlib import Path

from claims import Claims, passages
from papers import PAPERS, Paper, papers

PASS_MARK = 0.8  # the share of the planted faults that a reader has to find
FEWEST = 8  # planted faults, below which a score says too little
LONGEST_QUOTE = 600  # characters: a finding names its place
PAGES = ("printed.md", "README.md", "claims.md")
VERDICTS = ("open", "repaired", "rejected")


@dataclass
class Fault:
    found: str
    was: str
    why: str
    verdict: str = "open"
    severity: str = "minor"
    now: str = ""
    because: str = ""  # why it was rejected


@dataclass
class Reading:
    by: str
    date: str
    report: str  # the seal of the report. Its findings are in faults.toml under this name
    planted: int
    caught: int

    @property
    def passed(self) -> bool:
        return self.planted >= FEWEST and self.caught >= PASS_MARK * self.planted


@dataclass
class Record:
    """What readings.toml holds."""

    passages: dict[str, str] = field(default_factory=dict)
    readings: list[Reading] = field(default_factory=list)
    approval: dict[str, str] = field(default_factory=dict)


def spans(text: str, words: str) -> list[tuple[int, int]]:
    """Where `words` stand in `text`, whatever the breaks of the lines."""
    pattern = r"\s+".join(map(re.escape, words.split()))
    return [found.span() for found in re.finditer(pattern, text)] if pattern else []


def seal(text: str) -> str:
    return hashlib.sha256(" ".join(text.split()).encode()).hexdigest()[:16]


class Readings:
    def __init__(self, paper: Paper) -> None:
        self.paper = paper
        self.pages = {
            name: path.read_text(encoding="utf-8")
            for name in PAGES
            if (path := paper.folder / name).exists()
        }
        self.faults = [Fault(**entry) for entry in self._toml("faults.toml").get("fault", [])]
        kept = self._toml("readings.toml")
        self.record = Record(
            kept.get("passages", {}),
            [Reading(**entry) for entry in kept.get("reading", [])],
            kept.get("approval", {}),
        )

    def _toml(self, name: str) -> dict:
        path = self.paper.folder / name
        return tomllib.loads(path.read_text(encoding="utf-8")) if path.exists() else {}

    def passages(self) -> dict[str, str]:
        """Each passage of the paper and its README with its seal, by its heading."""
        found = passages(self.pages.get("printed.md", ""))
        found |= passages(self.pages.get("README.md", ""), "README")
        return {name: seal(text) for name, text in found.items()}

    def advice(self) -> str:
        """The seal of the advice to assessors as it is worded now."""
        claims = Claims(self.paper)
        return seal("\n".join(claims.text(claim) for claim in claims.claims if claim.advice))

    # --------------------------------------------------------------------------- what is wrong

    def problems(self) -> Iterator[str]:
        yield from self._faults()
        unread = [n for n, now in self.passages().items() if self.record.passages.get(n) != now]
        if unread:
            some = "; ".join(unread[:3]) + ("; ..." if len(unread) > 3 else "")
            yield f"{len(unread)} passages were not read as they stand: {some}"
        last = self.record.readings[-2:]
        if len(last) < 2:
            yield f"it needs two readings in a row, and has {len(last)}"
        for reading in last:
            who = f"reading {reading.report} of {reading.date}"
            if not reading.passed:
                yield f"{who} found {reading.caught} of {reading.planted} planted faults"
            if hard := self.substantial(reading):
                yield f"{who} found {hard} substantial faults"
        if self.record.approval.get("advice") != self.advice():
            yield "its author has not approved the advice to assessors as it is worded now"

    def substantial(self, reading: Reading) -> int:
        """How many substantial faults a reading brought to light."""
        return sum(
            fault.severity == "substantial" and fault.verdict != "rejected"
            for fault in self.faults
            if fault.found.endswith(f"reading {reading.report}")
        )

    def _faults(self) -> Iterator[str]:
        for fault in self.faults:
            start = " ".join(fault.was.split())[:70]
            if fault.verdict not in VERDICTS:
                yield f"faults.toml: {fault.verdict!r} is not a verdict: {start}"
            if fault.verdict == "open":
                yield f"a fault is open: {start}"
            if fault.verdict == "rejected" and not fault.because:
                yield f"a fault was rejected without a reason under `because`: {start}"
            if fault.verdict == "repaired" and not fault.now:
                yield f"a repaired fault has no `now`: {start}"
            back = [name for name, page in self.pages.items() if spans(page, fault.was)]
            if fault.verdict == "repaired" and back and not self._within_repair(fault):
                yield f"a repaired fault is back in {', '.join(back)}: {start}"

    def _within_repair(self, fault: Fault) -> bool:
        """A repair may add to the old words: then they stand in the page as a part of it."""
        return bool(spans(fault.now, fault.was))

    # ------------------------------------------------------------------------------- the sheet

    def plantable(self) -> list[Fault]:
        """Repaired faults that can be put back: their new words stand in the text."""
        return [
            fault
            for fault in self.faults
            if fault.verdict == "repaired"
            and fault.now
            and any(spans(page, fault.now) for page in self.pages.values())
        ]

    def sheet(self, folder: Path, seed: int, most: int) -> int:
        """Write the pages with faults put back, and the key beside the folder."""
        candidates = self.plantable()
        chosen = random.Random(seed).sample(candidates, min(most, len(candidates)))
        pages = dict(self.pages)
        planted = []
        for fault in chosen:
            changed = {name: _swap(page, fault) for name, page in pages.items()}
            if changed != pages:
                planted.append(fault)
                pages = changed
        folder.mkdir(parents=True)
        for name, page in pages.items():
            (folder / name).write_text(page, encoding="utf-8")
        lean = (self.paper.folder / "statements.md").read_text(encoding="utf-8")
        (folder / "statements.md").write_text(lean, encoding="utf-8")
        key = [f"paper = {self.paper.number}\nseed = {seed}\n"]
        key += [_table("[passages]", self.passages())]
        key += [_table("[[planted]]", {"was": f.was, "now": f.now}) for f in planted]
        _key(folder).write_text("\n".join(key), encoding="utf-8")
        return len(planted)

    # ------------------------------------------------------------------------------ what to keep

    def keep(self) -> None:
        """Write readings.toml."""
        record = self.record
        tables = [
            "# Written by tools/readings.py. Do not edit.\n",
            _table("[approval]", record.approval),
            *(_table("[[reading]]", vars(reading)) for reading in record.readings),
            _table("[passages]", record.passages),
        ]
        (self.paper.folder / "readings.toml").write_text("\n".join(tables), encoding="utf-8")

    def add_faults(self, faults: Iterable[Fault]) -> None:
        """Append faults to faults.toml, which people edit as well."""
        path = self.paper.folder / "faults.toml"
        text = path.read_text(encoding="utf-8") if path.exists() else FAULTS
        for fault in faults:
            text += "\n" + _table("[[fault]]", {k: v for k, v in vars(fault).items() if v})
        path.write_text(text, encoding="utf-8")


FAULTS = "# Every fault that a reader found in this paper. tools/readings.py explains the fields.\n"


def _swap(page: str, fault: Fault) -> str:
    for start, end in reversed(spans(page, fault.now)):
        page = page[:start] + fault.was + page[end:]
    return page


def _key(folder: Path) -> Path:
    return folder.with_name(folder.name + ".key.toml")


def _table(head: str, values: dict) -> str:
    """A TOML table. A JSON string is a TOML string as well."""
    lines = [
        f"{json.dumps(k, ensure_ascii=False) if ' ' in k or '.' in k or '/' in k else k} = "
        f"{json.dumps(v, ensure_ascii=False)}"
        for k, v in values.items()
    ]
    return "\n".join([head, *lines, ""])


class Report:
    """What one reader reported about a sheet, set against the key."""

    def __init__(self, path: Path) -> None:
        text = path.read_text(encoding="utf-8")
        given = tomllib.loads(text)
        self.name = seal(text)
        self.reader: str = given["reader"]
        self.complete: bool = given.get("everything_read", False)
        self.findings: list[dict] = given.get("finding", [])
        folder = path.with_name(path.name.partition(".")[0])
        self.key = tomllib.loads(_key(folder).read_text(encoding="utf-8"))
        self.pages = {
            name: (folder / name).read_text(encoding="utf-8")
            for name in PAGES
            if (folder / name).exists()
        }
        self.wrong = list(self._wrong())
        self.places = [self._places(finding["quote"]) for finding in self.findings]
        self.planted = [self._places(fault["was"]) for fault in self.key.get("planted", [])]

    def _wrong(self) -> Iterator[str]:
        """What makes a report unusable."""
        if not self.complete:
            yield "it does not say `everything_read = true`"
        for finding in self.findings:
            quote = finding["quote"]
            if not self._places(quote):
                yield f"the sheet does not have these words: {quote[:80]!r}"
            if len(quote) > LONGEST_QUOTE:
                yield f"a quote is longer than {LONGEST_QUOTE} characters: {quote[:80]!r}"
            if finding["severity"] not in ("substantial", "minor"):
                yield f"{finding['severity']!r} is not a severity"

    def _places(self, words: str) -> list[tuple[str, int, int]]:
        return [(name, *span) for name, page in self.pages.items() for span in spans(page, words)]

    def caught(self) -> list[bool]:
        """For each planted fault, whether a finding points at it."""
        return [any(_meet(plant, place) for place in self.places) for plant in self.planted]

    def new(self) -> list[int]:
        """The findings that point at no planted fault."""
        return [
            number
            for number, place in enumerate(self.places)
            if not any(_meet(plant, place) for plant in self.planted)
        ]


def _meet(one: list[tuple[str, int, int]], other: list[tuple[str, int, int]]) -> bool:
    return any(a[0] == b[0] and a[1] < b[2] and b[1] < a[2] for a in one for b in other)


def left_unfound(first: Report, second: Report) -> float:
    """An estimate of the faults that neither reader found (Chapman's form of capture and
    recapture). It is too low if both readers are blind to the same kind of fault."""
    ours, theirs = first.new(), second.new()
    both = sum(any(_meet(first.places[i], second.places[j]) for j in theirs) for i in ours)
    everything = (len(ours) + 1) * (len(theirs) + 1) / (both + 1) - 1
    return max(everything - (len(ours) + len(theirs) - both), 0.0)


def score(paths: list[Path]) -> None:
    reports = [Report(path) for path in paths]
    for report in reports:
        caught = report.caught()
        print(f"{report.reader}: {sum(caught)} of {len(caught)} planted faults found")
        for fault, found in zip(report.key.get("planted", []), caught, strict=True):
            if not found:
                print(f"  missed: {' '.join(fault['was'].split())[:110]}")
        for number in report.new():
            finding = report.findings[number]
            print(f"  new, {finding['severity']}: {' '.join(finding['quote'].split())[:110]}")
        print("".join(f"  NOT USABLE: {problem}\n" for problem in report.wrong), end="")
    if len(reports) == 2:
        print(f"Faults that neither found, an estimate: {left_unfound(*reports):.1f}")


def record(paper: Paper, path: Path) -> None:
    """Keep a whole reading. What it found that was not planted becomes an open fault."""
    report, readings = Report(path), Readings(paper)
    if report.wrong or report.key["paper"] != paper.number:
        sys.exit("\n".join([f"{path} cannot be kept", *report.wrong]))
    if any(kept.report == report.name for kept in readings.record.readings):
        sys.exit(f"{path} has been kept already: a second reading is a second reader's")
    today = datetime.datetime.now(tz=datetime.UTC).date().isoformat()
    caught = report.caught()
    new = [report.findings[number] for number in report.new()]
    readings.record.readings.append(
        Reading(report.reader, today, report.name, len(caught), sum(caught))
    )
    if readings.record.readings[-1].passed:
        readings.record.passages = report.key["passages"]
    readings.keep()
    found = f"{today} in reading {report.name}"
    readings.add_faults(
        Fault(found, f["quote"], f["why"], severity=f["severity"], now=f.get("now", ""))
        for f in new
    )


def recheck(paper: Paper, path: Path) -> None:
    """Seal the passages that a reader read again after a repair."""
    given = tomllib.loads(path.read_text(encoding="utf-8"))
    readings = Readings(paper)
    now = readings.passages()
    for name, sealed in given["passages"].items():
        if now.get(name) != sealed:
            sys.exit(f"{name!r} is not in the paper as it was read")
        readings.record.passages[name] = sealed
    readings.record.passages = {n: s for n, s in readings.record.passages.items() if n in now}
    readings.keep()


def changed(paper: Paper) -> None:
    """Print what a second look has to cover, in the form that --recheck takes."""
    readings = Readings(paper)
    old = readings.record.passages
    new = {name: now for name, now in readings.passages().items() if old.get(name) != now}
    print(_table("[passages]", new), end="")


def approve(paper: Paper, name: str) -> None:
    readings = Readings(paper)
    today = datetime.datetime.now(tz=datetime.UTC).date().isoformat()
    readings.record.approval = {"by": name, "date": today, "advice": readings.advice()}
    readings.keep()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("numbers", nargs="*", type=int)
    parser.add_argument("--sheet", type=Path, metavar="DIR", help="write a sheet for a new reader")
    parser.add_argument("--seed", type=int, default=0, help="which faults are planted")
    parser.add_argument("--plant", type=int, default=12, help="how many faults, at most")
    parser.add_argument("--score", type=Path, nargs="+", metavar="REPORT")
    parser.add_argument("--record", type=Path, metavar="REPORT")
    parser.add_argument("--changed", action="store_true", help="the passages to read again")
    parser.add_argument("--recheck", type=Path, metavar="REPORT")
    parser.add_argument("--approve", metavar="NAME")
    options = parser.parse_args()
    if options.score:
        score(options.score)
        return
    chosen = [p for p in papers() if not options.numbers or p.number in options.numbers]
    act = options.sheet or options.record or options.recheck or options.approve or options.changed
    if act and len(options.numbers) != 1:
        sys.exit("name one paper")
    if options.sheet:
        planted = Readings(chosen[0]).sheet(options.sheet, options.seed, options.plant)
        print(f"{options.sheet}: {planted} faults planted; the key is {_key(options.sheet)}")
        if planted < FEWEST:
            sys.exit(f"a reading of it does not count: {FEWEST} planted faults are the fewest")
    elif options.record:
        record(chosen[0], options.record)
    elif options.recheck:
        recheck(chosen[0], options.recheck)
    elif options.changed:
        changed(chosen[0])
    elif options.approve:
        approve(chosen[0], options.approve)
    else:
        sys.exit(1 if report(chosen) else 0)


def report(chosen: list[Paper]) -> bool:
    """Print what is open in each paper. True if a paper that is called finished is not."""
    failed = False
    for paper in chosen:
        problems = list(Readings(paper).problems())
        failed |= bool(problems) and paper.status == "finished"
        print(f"{paper.folder.relative_to(PAPERS)}: {len(problems)} things open ({paper.status})")
        print("".join(f"  {problem}\n" for problem in problems), end="")
    return failed


if __name__ == "__main__":
    main()
