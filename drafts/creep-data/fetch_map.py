"""Fetches the 2066 rupture tests with compositions of the Materials Algorithms Project and writes
them with column names to map-creep-rupture.csv, which git ignores: the source states no licence."""

import csv
import hashlib
import io
import tarfile
import urllib.request
from pathlib import Path

URL = "https://www.phase-trans.msm.cam.ac.uk/map/data/tar/creeprupt.tar"
SHA256 = "77f5fd53d919da9fe688137d8d392b0c13b3ce0a571a5c01f33fc63d7486b811"
NAMES = """
    rupture_h stress_MPa kelvin C Si Mn P S Cr Mo W Ni Cu V Nb N Al B Co Ta O normalising_K
    normalising_h normalising_cooling tempering_K tempering_h tempering_cooling annealing_K
    annealing_h annealing_cooling Re
""".split()  # noqa: SIM905


def main():
    """Downloads, compares the checksum and writes the table."""
    with urllib.request.urlopen(URL, timeout=60) as answer:
        data = answer.read()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise SystemExit("the file has changed since it was first used")
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        text = archive.extractfile("taka").read().decode("ascii")
    rows = [line.split() for line in text.splitlines() if line.strip()]
    target = Path(__file__).with_name("map-creep-rupture.csv")
    with open(target, "w", encoding="utf-8", newline="") as file:
        csv.writer(file, lineterminator="\n").writerows([NAMES, *rows])
    print(len(rows), "tests written to", target)


if __name__ == "__main__":
    main()
