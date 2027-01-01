# Creep and creep-rupture tests of steels: collected data

The tables of ten public reports and one article on types 304 and 316 stainless steel, 2.25Cr-1Mo,
modified 9Cr-1Mo and optimised Grade 92 steel, in one table with uniform units. Every test carries
its source, table and page. The composition and the grain size are given for the heats for which a
source states them.

## Files

| File | Content |
|---|---|
| [`creep-data.xlsx`](creep-data.xlsx) | All of the following in one workbook: tests, heats, doubtful values, references, meaning of the columns |
| [`creep-tests.csv`](creep-tests.csv) | One row per test and source |
| [`heats.csv`](heats.csv) | Composition and grain size of the heats, with source |
| [`doubtful.csv`](doubtful.csv) | Printed values that contradict other values, with the reason |
| [`references.bib`](references.bib), [`references.csv`](references.csv) | Sources, for reference managers and for spreadsheets. The key is the column `source` |
| [`transcribed/`](transcribed) | The tables as they are printed, with the original units and columns |
| [`build.py`](build.py), [`spreadsheet.py`](spreadsheet.py) | Make the combined files from the transcribed tables |
| [`check.py`](check.py) | Checks the combined table |
| [`fetch_map.py`](fetch_map.py) | Fetches 2,066 further rupture tests with compositions of 2.25Cr and 9 to 12 % Cr steels from the University of Cambridge. They state no licence and are therefore not stored here |

## Number of tests

<!-- counts -->
| Source | Steel | Tests | With creep rate | With rupture life | Given by another source | Temperature, °C | Longest time, h |
|---|---|---|---|---|---|---|---|
| `ornl-5285` | 304 | 414 | 308 | 382 | 1 | 482 to 816 | 65,028 |
| `ornl-tm-7110` | 316 | 273 | 174 | 215 | 0 | 482 to 871 | 31,980 |
| `ornl-tm-9896` | 304, 316, CF8M, 2.25Cr-1Mo | 57 | 56 | 14 | 0 | 399 to 704 | 117,149 |
| `conf-740606-9` | 2.25Cr-1Mo | 73 | 73 | 73 | 0 | 454 to 565 | 4,134 |
| `ornl-tm-12429` | 2.25Cr-1Mo | 167 | 162 | 131 | 0 | 482 to 649 | 126,746 |
| `ornl-tm-10504` | mod. 9Cr-1Mo | 42 | 38 | 12 | 0 | 427 to 704 | 68,637 |
| `doe-id14712-5` | mod. 9Cr-1Mo | 205 | 151 | 205 | 0 | 450 to 650 | 43,918 |
| `ornl-tm-2018-972` | optimised Grade 92 | 25 | 18 | 22 | 0 | 550 to 650 | 39,863 |
| `ornl-5565` | 304 | 95 | 0 | 84 | 50 | 482 to 871 | 22,222 |
| `sikka-1975` | 304, 316 | 131 | 129 | 131 | 106 | 538 to 649 | 5,260 |
| **Different tests** | | **1325** | **1004** | **1112** | | | |
<!-- /counts -->

A test that two sources give appears twice. One row names the other in `duplicate_of`. An evaluation
uses the rows in which `duplicate_of` is empty and leaves out the field named in `exclude`.

## Columns of `creep-tests.csv`

| Column | Meaning |
|---|---|
| `id` | Number of the row: source and position in the source |
| `source` | Key of the source in `references.bib` |
| `table` | Table of the source |
| `page` | Printed page number |
| `test` | Number of the test or specimen, if the source gives one |
| `steel` | Grade |
| `heat_id` | Key of the heat in `heats.csv`. Empty if the composition is not known here |
| `heat` | Heat as the source prints it |
| `product` | Product form |
| `condition` | Heat treatment. M: mill-annealed. R1065, R1200, R1350: reannealed 0.5 h at that temperature in °C. t: transverse specimen |
| `environment` | Test atmosphere, if stated |
| `aged_C` | Temperature of ageing without load before the test, °C |
| `aged_h` | Duration of this ageing, h |
| `celsius` | Test temperature, °C |
| `stress_MPa` | Initial (engineering) stress at constant load, MPa |
| `tensile_MPa` | Ultimate tensile strength of the heat at the test temperature, MPa |
| `status` | ruptured, discontinued, in progress, or no rupture (the source does not say why) |
| `hours` | Time at the end of the test or at the time of the report, h |
| `rupture_h` | Time to rupture, h. Empty if the specimen did not rupture |
| `rate_percent_per_h` | Minimum creep rate, % per hour |
| `rate_per_s` | The same as strain per second |
| `loading_strain_percent` | Strain on loading, % |
| `rupture_strain_percent` | Strain or elongation at rupture, %, as the source defines it |
| `area_percent` | Reduction of area, % |
| `primary_end_h` | Time to the end of primary creep, h |
| `secondary_end_h` | Time to the end of secondary creep, h |
| `tertiary_h` | Time to tertiary creep as the source defines it (mostly 0.2 % offset), h |
| `t1_h` | Time to 1 % creep strain, h |
| `t2_h` | Time to 2 % creep strain, h |
| `t5_h` | Time to 5 % creep strain, h |
| `duplicate_of` | Row of another source that gives the same test |
| `exclude` | Field that an evaluation should leave out, see `doubtful.csv` |
| `note` | Remark on a doubtful value, and the values of the other source that differ |

## Method and verification

**Scanned tables.** ORNL-5285, ORNL/TM-7110 (Table C1) and ORNL/TM-12429 were read by eye from
enlarged pages. Each printed digit was then compared with the mean image of the digits of its kind
on the same pages, and every disagreement was inspected again. This comparison corrected two values
of ORNL-5285 and 18 of ORNL/TM-12429, mostly a 6 read as an 8 or the reverse. About ten digits of
ORNL/TM-12429 remain uncertain between 6 and 8; most of them concern the reduction of area.

**Other scanned tables.** ORNL/TM-7110 (Tables 9, 10 and 12), ORNL/TM-9896, CONF-740606-9,
ORNL/TM-10504 and ORNL-5565 were read by eye and compared with two machine readings of the same
line. All values but about 30 occur in a machine reading, and those were inspected.

**Digital tables.** DOE/ID14712-5 and ORNL/TM-2018/972 were taken from the text of the files.

**Contradictions.** [`check.py`](check.py) tests relations that hold for every constant-load test:
the minimum creep rate multiplied by the life does not exceed the strain at rupture, and the minimum
creep rate multiplied by the time between 1 and 2 % strain does not exceed 1 %. The program allows
35 % and 60 % more for rounding and for the reading of the creep curves. Values that fail are listed in
[`doubtful.csv`](doubtful.csv). They are copied as printed and not corrected.

**Tests in two sources.** Two rows of different sources with the same steel, temperature and ageing are
one test in five cases, which [`build.py`](build.py) states with their tolerances:

- heat, stress, life and creep rate agree;
- heat, stress and life agree, and the creep rates were evaluated or rounded differently;
- heat, life and creep rate agree, and the stresses differ;
- stress, life and creep rate agree, and the heats differ;
- heat, stress and creep rate agree, and the lives differ in one digit.

In the last three cases one of the two printed values is wrong. `check.py` fails if two rows of
different sources agree in life and creep rate and are not marked. ORNL-5285 (1977) is used before the
compilation of the article of 1975. The differing values were compared with the figures of ORNL-5285,
which show the same tests against the tensile strength of the heat, and with the other tests of the heat:

| Heat | Temperature, °C | Life, h | ORNL-5285 | Compilation of 1975 | Used |
|---|---|---|---|---|---|
| 796 | 593 | 286.7 | 207 MPa | 241 MPa | 207 MPa |
| 926 | 593 | 2580.2 | 207 MPa | 241 MPa | 207 MPa |
| 414 | 593 | 1958.6 | 200 MPa | 207 MPa | 200 MPa, not decided |
| 807 | 649 | 26.8 | 241 MPa | 172 MPa | 172 MPa |
| 380 or 330 | 593 | 738.4 and 168.1 | heat 380 | heat 330 | heat 380 |
| 330 or 283 | 593 | 91.2 | heat 330 | heat 283 | heat 330, not decided |

## Limitations

- The article of 1975 (`sikka-1975`) was not seen. Its tests, compositions and grain sizes are taken
  from a published compilation with the licence CC BY 4.0. Its values that disagree with ORNL-5285 or
  with each other are listed as doubtful. The sulphur content of 0.11 % of heat 797
  is probably a misprint of 0.011 %.
- The heats of data sheet ASTM DS 5S1 and of the other laboratories in ORNL/TM-7110, Table C1, have
  no composition here.
- The sources define the strain at rupture and the onset of tertiary creep in different ways.
- Two different tests with equal results would be taken for one. A test that is printed with two
  different values in two of the quantities is not recognised. Two such pairs are possible and remain
  as four tests: heat 926 at 593 °C and 241 MPa (673.7 and 639.5 h, both 0.015 % per h), and heat 544 at
  649 °C (47.0 h and 0.595 % per h, 45.6 h and 0.59 % per h).
- ORNL-5285, ORNL-5565 and ORNL/TM-9896 carry an old notice that restricted their distribution. In the
  files that the United States Department of Energy now offers to the public the notice is crossed
  out, in one with the remark "approved for public release".
