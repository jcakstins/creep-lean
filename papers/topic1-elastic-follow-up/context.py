"""What every section of the paper is written from."""

from __future__ import annotations

from dataclasses import dataclass

from numbered import Numbered
from sources import Sources


@dataclass(frozen=True)
class Context:
    sources: Sources
    numbered: Numbered

    @property
    def results(self) -> dict:
        """The numerical results, as study.py wrote them."""
        return self.sources.results
