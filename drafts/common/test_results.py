"""Tests of results.py: uv run pytest common, from drafts/."""

import json

import numpy as np
import pytest
from common import results
from common.results import Table, differences, keep, load, rounded

COLUMNS = {"bar": "", "stress": "MPa", "life": "h"}
ROWS = [["thin", 100, 12.3456789], ["thick", 50, None]]


def table(rows=ROWS, **changes):
    return Table("Life of two bars", COLUMNS | changes, rows)


@pytest.fixture
def program(tmp_path, monkeypatch):
    """A program in a draft of its own."""
    monkeypatch.setattr(results, "DRAFTS", tmp_path)
    (tmp_path / "bars").mkdir()
    return str(tmp_path / "bars/life.py")


def test_a_written_table_is_read_back_with_all_digits(program, tmp_path):
    keep(program, {"life": table()}, write=True)
    assert load("bars/life") == table()
    stored = json.loads((tmp_path / "bars/results/life.json").read_text(encoding="utf-8"))
    assert stored["program"] == "drafts/bars/life.py"
    assert stored["command"] == "uv run bars/life.py --write"


def test_numbers_of_numpy_are_stored_as_numbers(program):
    keep(program, {"life": table([["thin", np.int64(3), np.float64(0.1)]])}, write=True)
    assert load("bars/life").rows == [["thin", 3, 0.1]]


def test_equal_numbers_pass_and_rounding_counts_as_equal(program):
    keep(program, {"life": table()}, write=True)
    keep(program, {"life": table([["thin", 100, 12.3456789 * (1 + 1e-9)], ROWS[1]])}, write=False)


@pytest.mark.parametrize(
    "rows",
    [
        [["thin", 100, 12.3457], ROWS[1]],
        [["thin", 100, None], ROWS[1]],
        [["flat", 100, 12.3456789], ROWS[1]],
        [["thin", 100, 12.3456789], ["thick", 50, 0.0]],
        ROWS[:1],
    ],
)
def test_another_number_stops_the_program_and_leaves_the_file(program, rows):
    keep(program, {"life": table()}, write=True)
    with pytest.raises(SystemExit, match="life"):
        keep(program, {"life": table(rows)}, write=False)
    assert load("bars/life") == table()


def test_a_small_number_that_becomes_zero_is_a_difference():
    assert differences(table([["thin", 1, 1e-30]]), table([["thin", 1, 0.0]]), 1e-6)


def test_another_unit_is_a_difference():
    assert differences(table(), table(life="s"), 1e-6)


def test_a_row_without_a_cell_is_refused():
    with pytest.raises(ValueError, match="3 columns"):
        table([["thin", 100]])


def test_records_name_the_columns():
    assert table().records()[1] == {"bar": "thick", "stress": 50, "life": None}


def test_the_screen_shows_four_digits():
    assert str(table()).splitlines()[2:] == [
        "bar | stress | life",
        "thin | 100 | 12.35",
        "thick | 50 | -",
    ]


def test_a_rounded_number_is_the_printed_one():
    assert rounded(2 / 3, ".2f") == 0.67
    assert rounded(2848031.4, ".3g") == 2.85e6
