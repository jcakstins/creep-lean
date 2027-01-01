"""Writes pages/sources.html: data, proofs, programs and references. `references.json` holds the records of the DOIs (Crossref)."""

import json, re, csv, html, pathlib

B = "https://github.com/jcakstins/creep-lean/blob/claude/optimistic-galileo-i2lvy1/drafts/"
T = pathlib.Path(__file__).resolve().parents[2]
S = pathlib.Path(__file__).parent


def link(f, t=None):
    assert (T / f).exists(), f
    return f'<a href="{B}{f}">{t or f.split("/")[-1]}</a>'


q = "".join(p.read_text() for p in (T / "textbook/pages").glob("*.html") if p.name != "sources.html")
refs = json.loads((S / "references.json").read_text())


def entry(d):
    m = refs[d]
    a = [
        f"{'. '.join(w[0] for w in re.split(r'[ .-]+', x.get('given', '').strip()) if w)}. {x['family'].title() if x['family'].isupper() else x['family']}"
        for x in m["author"]
    ]
    a = [
        x.replace("Skienička", "Sklenička")
        .replace("Milicka", "Milička")
        .replace(" liu", " Liu")
        .replace("Dobes", "Dobeš")
        for x in a
    ]
    y = m["issued"]["date-parts"][0][0]
    t = html.escape(m["title"][0].replace("‐", "-").replace(" ", " "))
    j = html.escape((m.get("container-title") or [""])[0]).replace("Tetsu-to-Hagane", "Tetsu-to-Hagané")
    if d == "10.1115/1.4015916":
        j = "Transactions of the ASME"
    if d == "10.1007/s10853-013-7709-7":
        y = 2014
    p = (
        (m.get("page") or m.get("article-number") or "")
        .replace("I-505-I-520", "I-505 to I-520")
        .replace("-", "–")
        .replace("I–505 to I–520", "I-505 to I-520")
    )
    v = (m.get("volume") or "").replace("-", "–")
    who = ", ".join(a[:-1]) + (" and " if len(a) > 1 else "") + a[-1]
    body = f"<i>{t}</i>" if not j or j.startswith("Springer Series") else f"{t}, <i>{j}</i>"
    return (
        re.sub(r"^.*\. ", "", a[0]).lower(),
        y,
        f'<li>{who}, {body}{" " + v if v else ""}{", " + p if p else ""}, {y}, <a href="https://doi.org/{html.escape(d)}">doi:{html.escape(d)}</a>.</li>',
    )


items = [
    entry(d) for d in refs if d not in ("10.1007/s10853-013-7709-7x", "10.1016/j.ijpvp.2025.105627")
]
items += [
    (
        "frost",
        1982,
        '<li>H. J. Frost and M. F. Ashby, <i>Deformation-Mechanism Maps</i>, 1982, chapters 2 and 8, <a href="https://defmech.engineering.dartmouth.edu">online edition</a>.</li>',
    ),
    (
        "hart",
        1970,
        "<li>E. W. Hart, A phenomenological theory for plastic deformation of polycrystalline metals, <i>Acta Metallurgica</i> 18, 599, 1970.</li>",
    ),
    (
        "maleki",
        2013,
        "<li>S. Maleki, A. Mehmanparast and K. Nikbin, ASME Pressure Vessels and Piping Conference, Paris, 2013. Crack growth models for P91 steel. Abstract.</li>",
    ),
    (
        "chen",
        2026,
        '<li>Chen, Kang, Shen, Tu, Liu et al., preprint on a machine-checked foundation of cumulative fracture mechanics, 2026, <a href="https://arxiv.org/abs/2612.13267">arXiv:2612.13267</a>. Abstract.</li>',
    ),
]
items.sort(key=lambda x: (x[0], x[1]))
for n, y, _ in items:
    if not re.search(rf"{n}\b[^<]{{0,120}}{y}", q, re.I):
        print("not cited:", n, y)


def table(head, rows, cls="stack"):
    return (
        f'<div class="scroll"><table class="{cls}"><thead><tr>'
        + "".join(f"<th>{h}</th>" for h in head)
        + "</tr></thead><tbody>\n"
        + "\n".join("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>" for r in rows)
        + "\n</tbody></table></div>"
    )


def doi(d):
    return f'<a href="https://doi.org/{d}">doi:{d}</a>'


R = {r["key"]: r for r in csv.DictReader(open(T / "creep-data/references.csv"))}
counts = [
    l.split("|")[1:-1]
    for l in (T / "creep-data/README.md")
    .read_text()
    .split("<!-- counts -->")[1]
    .split("<!-- /counts -->")[0]
    .splitlines()
    if l.startswith("| `")
]
steel = {"mod. 9Cr-1Mo": "Grade 91", "optimised Grade 92": "Grade 92, optimised"}
tests = []
for c in counts:
    k = c[0].strip(" `")
    r = R[k]
    names = [a.split(",")[0] for a in r["author"].split(" and ")]
    tests.append(
        [
            f"{' and '.join([', '.join(names[:-1]), names[-1]]) if len(names) > 1 else names[0]}, {r['title']}, {r['number'] or r['journal'] + ' ' + r['volume'] + ', ' + r['pages'].replace('--', '–')}, {r['year']}, "
            + (doi(r["doi"]) if r["doi"] else f'<a href="{r["url"]}">OSTI</a>'),
            c[1]
            .strip()
            .replace("mod. 9Cr-1Mo", "Grade 91")
            .replace("optimised Grade 92", "Grade 92, optimised"),
            c[2].strip(),
            c[6].strip(),
        ]
    )
head = ["Report", "Steel", "Tests", "Temperature, °C"]
lean = [
    ("textbook/Foundations.lean", "1", "Relations of chapter 1"),
    ("crack-tip-energy/CrackTipEnergy.lean", "2", "Energy flux at a growing crack tip"),
    ("textbook/CrackTipEnergyNotes.lean", "2", "Worked relations and exercises of chapter 2"),
    ("crack-life-bound/CrackLife.lean", "3", "Guaranteed life of a creeping body with cracks"),
    ("textbook/CrackLifeNotes.lean", "3", "Worked relations and exercises of chapter 3"),
    ("creep-exponent/CreepExponent.lean", "4.1, 4.2", "Scaling law and sum rule"),
    (
        "stress-exponent/StressExponent.lean",
        "4.3 to 4.6",
        "Forms of the creep law, temperature test, rapid changes",
    ),
    ("textbook/StressExponentNotes.lean", "4", "Worked relations and exercises of chapter 4"),
    ("strength-evolution/StrengthEvolution.lean", "5", "Creep with a state that changes"),
    ("textbook/StrengthNotes.lean", "4.5, 4.6, 5", "Worked relations and exercises"),
    ("exponent-statistics/HeatFactors.lean", "6.1, 6.2", "Factors on strength and on time"),
    (
        "exponent-statistics/StatisticalInference.lean",
        "6.3, 6.4",
        "Statistical statements with their assumptions",
    ),
    ("textbook/HeatsNotes.lean", "6", "Worked relations and exercises of chapter 6"),
    (
        "crack-tip-exponent/CrackTipExponent.lean",
        "7.1",
        "Creep rate on the path towards a crack tip",
    ),
    (
        "textbook/CrackTipExponentNotes.lean",
        "7.1",
        "Linear adaptation, groups in two fields, exercises",
    ),
    ("rupture-time-scale/RuptureTimeScale.lean", "7.2", "One and two thermally activated factors"),
    (
        "textbook/OpenNotes.lean",
        "7.2, 8",
        "Relations used to explain the open questions, exercises of section 7.2",
    ),
]
have = {str(p.relative_to(T)) for p in T.glob("*/*.lean")}
assert have == {l[0] for l in lean}, have ^ {l[0] for l in lean}
prog = [
    (
        "2",
        ["crack-tip-energy/tip_numbers.py", "crack-tip-energy/opening_mode.py"],
        "Numerical tests of the theorems, independent algebra of the opening mode",
    ),
    (
        "3",
        [
            "crack-life-bound/crack_life.py",
            "crack-life-bound/early_creep.py",
            "crack-life-bound/creep_power.py",
            "crack-life-bound/calculix_life.py",
            "crack-life-bound/example.py",
            "crack-life-bound/test_calculix_life.py",
        ],
        "Growth of cracks in a plate, guaranteed life from finite element files, comparison with exact solutions",
    ),
    (
        "4.1, 4.2",
        ["creep-exponent/dislocations.c", "creep-exponent/sum_rule.py"],
        "Simulation of parallel dislocations, sum rule",
    ),
    (
        "4.3 to 4.6",
        [
            "stress-exponent/compare.py",
            "stress-exponent/changes.py",
            "stress-exponent/two_speeds.py",
            "stress-exponent/two_speeds.c",
        ],
        "Comparison with creep rates, tests with changes of the stress, simulation with glide and climb",
    ),
    (
        "5",
        ["strength-evolution/evaluate.py", "strength-evolution/timescales.py"],
        "Relaxation and creep tests",
    ),
    (
        "6",
        [
            "exponent-statistics/groups.py",
            "exponent-statistics/model.py",
            "exponent-statistics/heatstats.py",
            "exponent-statistics/evaluate.py",
            "exponent-statistics/report.py",
        ],
        "Selection of the tests, regression with effects of the heats, tests of the method",
    ),
    (
        "Creep data",
        [
            "creep-data/build.py",
            "creep-data/check.py",
            "creep-data/spreadsheet.py",
            "creep-data/fetch_map.py",
        ],
        "Combination and check of the tables, retrieval of the Cambridge data",
    ),
    (
        "Graphs",
        sorted(str(p.relative_to(T)) for p in (T / "textbook/data").glob("*.py")),
        "Values of the graphs of this book",
    ),
]
out = f'''<p class="lead">This chapter lists the data, the programs, the proofs and the literature on which the book rests. Files are linked to the public repository of the work. Data that may not be passed on, or that state no licence, are named and not stored there.</p>

<h2>Creep tests</h2>
<p>The collection {
    link("creep-data/creep-tests.csv")
} contains the tables of ten public reports and one article, with the source, the table and the page of each test. It has 1,341 different tests, of which 1,018 have a minimum creep rate and 1,128 a life to rupture. {
    link("creep-data/heats.csv")
} gives compositions and grain sizes, and {
    link("creep-data/doubtful.csv")
} the printed values that contradict others. The <a href="{
    B
}creep-data/README.md">description</a> states how the tables were read and checked.</p>
{table(head, tests)}
<p class="note">A test that two sources give is counted for both in this table and once in the total. The article of 1975 was not seen. Its tests are taken from the compilation of Lee, Merickel, Vakanski et al., 2026, {
    doi("10.24435/materialscloud:jt-sm")
}, licence CC BY 4.0. Optimised specifications for Types 304 and 316: ORNL-6005, 1984, {
    doi("10.2172/707698")
}.</p>

<h2>Further data</h2>
{
    table(
        ["Data", "Used in", "Availability"],
        [
            [
                "Types 316H and A709: " + doi("10.24435/materialscloud:99-xr"),
                '<a href="exponent-data.html">4.5</a>',
                f"Licence CC BY 4.0. Selection in {link('stress-exponent/data/database.csv')}",
            ],
            [
                'Grade 91: creep rates and fitted equations of K. Kimura et al., Science and Technology of Advanced Materials: Methods 5, 2025, Fig. 15 and Table 9, <a href="https://mdr.nims.go.jp/filesets/cfcc2ec3-714f-4812-b293-52aa37b176a3/download">full text</a>',
                '<a href="exponent-data.html">4.5</a>, 5',
                f"Points read from the figure: {link('stress-exponent/data/grade91.csv')}. Constants copied from the table: {link('stress-exponent/data/nims.csv')}. The data sheets of the institute are not stored",
            ],
            [
                'T91 tube with changes of the stress: H. Hayakawa et al., Tetsu-to-Hagané 89, 1076, 2003, <a href="https://www.jstage.jst.go.jp/article/tetsutohagane1955/89/10/89_10_1076/_pdf">full text</a>',
                '<a href="rapid-changes.html">4.6</a>',
                f"Values read from figures: {link('stress-exponent/data/increments.csv')}. The figures are not stored",
            ],
            [
                'Previous exposure of Grade 91: ORNL-6303, 1986, <a href="https://www.osti.gov/servlets/purl/712852">OSTI 712852</a>, and ORNL/TM-10504',
                '<a href="rapid-changes.html">4.6</a>',
                f"Public reports: {link('stress-exponent/data/aged.csv')}",
            ],
            [
                'P92 pipe at 650 °C: S. Khayatzadeh et al., Engineering Fracture Mechanics, 2017, <a href="https://strathprints.strath.ac.uk/60381/">accepted manuscript</a>',
                '<a href="relaxation-data.html">5.3</a>',
                f"Values read from figures: {link('strength-evolution/data/relaxation.csv')}, {link('strength-evolution/data/creep.csv')}. The figures are not stored",
            ],
            [
                'Relaxation of Grade 91: Japan Atomic Energy Agency, 2007, <a href="https://www.osti.gov/servlets/purl/974282">OSTI 974282</a>',
                '<a href="relaxation-data.html">5.3</a>',
                f"Values read from figures of a public report: {link('strength-evolution/data/relaxation.csv')}",
            ],
            [
                '2.25Cr, 9Cr and 12Cr steels, 2,066 rupture tests with compositions: F. Brun and T. Yoshida, <a href="https://www.phase-trans.msm.cam.ac.uk/map/data/materials/creeprupt-b.html">MAP_DATA_CREEP_RUPTURE</a>, University of Cambridge',
                '<a href="heats.html">6</a>',
                f"<b>No licence stated. Not stored and not to be passed on.</b> {link('creep-data/fetch_map.py')} retrieves the file from the source",
            ],
            [
                "Exponents and activation energies in two ranges of stress",
                '<a href="exponent-data.html">4.5</a>',
                f"Published values with the source of each line: {link('stress-exponent/data/literature.csv')}",
            ],
        ],
    )
}

<h2>Proofs</h2>
<p>The files are written in Lean 4 with the library Mathlib. They contain no unproved step and no added axiom. Each result that the book marks as proved shows its statement below the text.</p>
{table(["File", "Chapter", "Content"], [[link(f), c, t] for f, c, t in lean])}

<h2>Programs</h2>
{
    table(
        ["Chapter", "Programs", "Content"],
        [[c, ", ".join(link(f) for f in fs), t] for c, fs, t in prog],
    )
}

<h2 id="references">References of chapters 7 and 8</h2>
<p>The bibliographic data were compared with the record of the DOI where one is given. Of most of these works, only the abstract or the bibliographic record was read. A statement that something was not found refers to this search.</p>
<ul>
{chr(10).join(i[2] for i in items)}
</ul>

<h2>References of chapters 1 to 6</h2>
<h3>Foundations</h3>
<ul>
<li>G. A. Webster and R. A. Ainsworth, <i>High Temperature Component Life Assessment</i>, Chapman &amp; Hall, London, 1994, {
    doi("10.1007/978-94-017-1771-7")
}.</li>
<li>F. C. Monkman and N. J. Grant, An empirical relationship between rupture life and minimum creep rate in creep-rupture tests, <i>Proceedings of the American Society for Testing Materials</i> 56, 593–620, 1956. Cited from Webster and Ainsworth.</li>
<li>J. W. Hutchinson, Singular behaviour at the end of a tensile crack in a hardening material, <i>Journal of the Mechanics and Physics of Solids</i> 16, 13–31, 1968, {
    doi("10.1016/0022-5096(68)90014-8")
}.</li>
<li>J. R. Rice and G. F. Rosengren, Plane strain deformation near a crack tip in a power-law hardening material, <i>Journal of the Mechanics and Physics of Solids</i> 16, 1–12, 1968, {
    doi("10.1016/0022-5096(68)90013-6")
}.</li>
<li>J. R. Rice, A path independent integral and the approximate analysis of strain concentration by notches and cracks, <i>Journal of Applied Mechanics</i> 35, 379–386, 1968, {
    doi("10.1115/1.3601206")
}.</li>
<li>J. D. Landes and J. A. Begley, A fracture mechanics approach to creep crack growth, <i>Mechanics of Crack Growth</i>, ASTM, 128–148, 1976, {
    doi("10.1520/stp33943s")
}.</li></ul>
<h3>Energy at a growing crack tip</h3>
<ul>
<li>F. Nilsson and P. Ståhle, Crack growth criteria and crack tip models, <i>Solid Mechanics Archives</i> 13, 193–238, 1988.</li>
<li>C. Y. Hui and H. Riedel, 1981, and L. N. McCartney, 1982: see the list above.</li></ul>
<h3>Guaranteed life</h3>
<p>The list with nine entries is in <a href="life-tests.html#literature">section 3.5</a>.</p>
<h3>Stress exponent</h3>
<ul>
<li>J. Weertman, <i>Journal of Applied Physics</i> 28, 362, 1957.</li>
<li>M. Zaiser and S. Sandfeld, Scaling properties of dislocation simulations in the similitude regime, 2014, <a href="https://arxiv.org/abs/1404.0230">arXiv:1404.0230</a>.</li>
<li>F. R. N. Nabarro, <a href="https://researchspace.csir.co.za/bitstream/10204/727/1/nabarro_2004.pdf">Do we have an acceptable model of power-law creep?</a>, 2004.</li>
<li>E. A. Marquis, D. N. Seidman and D. C. Dunand, <a href="https://www.dunand.northwestern.edu/pdf/Marquis2003a.pdf">Effect of Mg addition on the creep and yield behavior of an Al–Sc alloy</a>, 2003.</li>
<li>Y. Kondo, T. Matsuo and R. Tanaka, <i>Tetsu-to-Hagané</i> 71, 1002, 1985, {
    doi("10.2355/tetsutohagane1955.71.8_1002")
}.</li>
<li>D. C. Dunand and A. M. Jansen, <a href="https://dunand.northwestern.edu/pdf/Dunand1997b.pdf">Acta Materialia 45, 4569</a>, 1997.</li>
<li>M. Whittaker, M. Evans and B. Wilshire, <i>Materials Science and Engineering A</i> 552, 145, 2012, {
    doi("10.1016/j.msea.2012.05.023")
}.</li>
<li>G. Potirniche et al., Final Report NEUP 09-835, University of Idaho, <a href="https://www.osti.gov/servlets/purl/1110643">OSTI 1110643</a>.</li>
<li>K. Sawada et al., <i>Tetsu-to-Hagané</i> 111, 51, 2025, {
    doi("10.2355/tetsutohagane.TETSU-2024-114")
}.</li>
<li>H. Hayakawa et al., <i>Journal of the Society of Materials Science, Japan</i> 58, 128, 2009, <a href="https://www.jstage.jst.go.jp/article/jsms/58/2/58_2_128/_pdf">full text</a>.</li>
<li>C. R. Brinkman et al., 1992, <a href="https://www.osti.gov/servlets/purl/7183207">OSTI 7183207</a>.</li></ul>
<h3>Change of strength</h3>
<ul>
<li>K. Guguloth, J. Swaminathan and R. N. Ghosh, Creep life prediction of P91 steel from stress relaxation tests, ECCC Conference, Rome, 2014, <a href="https://eprints.nmlindia.org/id/eprint/7439/">repository</a>.</li>
<li>S. Holmström et al., Engineering models for softening and relaxation of Gr. 91 steel in creep-fatigue conditions, <i>International Journal of Structural Integrity</i> 8, 670, 2017.</li>
<li>A work hardening correction of stress relaxation data, <i>Scripta Metallurgica</i> 8, 1974, {
    doi("10.1016/0036-9748(74)90486-4")
}.</li>
<li>W. Blum, Discussion: Activation volumes of plastic deformation of crystals, <i>Scripta Materialia</i>, 2018.</li></ul>
<h3>Heats and composition</h3>
<ul>
<li>V. K. Sikka, A. J. Moorhead and C. R. Brinkman, Influence of small amounts of niobium on mechanical and corrosion properties of Type 304 stainless steel, ASTM, 69–102, 1979, {
    doi("10.1520/STP38354S")
}. Abstract.</li>
<li>K. Sawada et al., Effect of initial microstructure on creep strength of ASME Grade T91 steel, <i>ISIJ International</i> 60, 382–391, 2020, {
    doi("10.2355/isijinternational.ISIJINT-2019-358")
}.</li></ul>
'''
(T / "textbook/pages/sources.html").write_text(out)
