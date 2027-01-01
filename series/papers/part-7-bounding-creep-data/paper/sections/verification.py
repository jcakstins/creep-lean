"""Section 7: application to finite element models, discretisation error and comparison with
CalculiX."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

import figures
import schematic
import tables
from facts import AT_CORNER, CREPT, FAR, facts, percent, span
from pipe import REACH


def section(paper: Context) -> list:
    results = paper.results
    f = facts(paper)
    corner, crept = f.converged[AT_CORNER], f.converged[CREPT]
    near, longest = f.pipe_edges
    return [
        "## Application to finite element models {#sec:fe}",
        text(
            "The theorems apply to a finite element model with its given discretisation. In this",
            "section the bounds are computed, their sharpness is assessed and the discretisation",
            "error is quantified. The creep law in the middle of each band is Norton's law,",
            "$dot(macron(epsilon)) = A macron(sigma)^n$ with the von Mises stress $macron(sigma)$,",
            "a factor $A$ and the exponent $n$, and the band extends from $1 \\/ F$ to",
            "$F$ times this rate. The solution for the middle of the band is referred to as the",
            "*reference solution*. The *most adverse material found* is a material in the band",
            "obtained by step 2 of @sec:recipe. The maximum over the band is therefore not less",
            "than its value and not greater than the bound, and the difference between the two is",
            "an upper limit of the overestimate by the bound.",
        ),
        "### Beam section and plate with a hole {#sec:section}",
        text(
            "The first model is a beam section of six equal fibres in tension with a small bending",
            "moment, with $n = 5$. The second is a plate with a hole, a quarter of which is",
            f"discretised into {f.plate} with four nodes, also with $n = 5$. The results are given",
            "in @tbl:close. For narrow scatter the bound is almost exact. For $F = 2$, where the",
            "highest creep rate is four times the lowest, it is at most",
            f"{percent(max(f.close_excess))} % above the most adverse material found. At the least",
            "stressed face the fast solution underestimates the strain of this material by a",
            f"factor of {sig(f.least, 2)}.",
        ),
        tables.close(results),
        "### Branched steam pipe {#sec:pipe}",
        text(
            "The component is shown in @fig:branch. Its creep law is fitted to the minimum creep",
            "rates of the steel X20Cr13 at 500 °C of @sec:relaxation: $n =",
            f"{f.pipe['exponent']:.2f}$ and a rate of {f.pipe_rate} per hour at 240 MPa. It is",
            "loaded for 5 000 hours at 30 MPa. By symmetry a quarter is modelled, with",
            f"{f.elements} ten-node tetrahedra and {f.unknowns} unknown displacements. Three",
            "quantities are evaluated: the mean hoop strain at the corner, the mean accumulated",
            "equivalent creep strain at the corner, which gives the creep damage when divided by",
            "the ductility, and the mean hoop strain of the pipe remote from the branch. The",
            "mean at the corner has the weight $(1 - (r \\/ R)^2)^2$ at the distance $r < R =",
            "16$ mm from the corner. This weight decreases smoothly to zero, so that the",
            "selection of the region does not depend on the mesh.",
        ),
        tb.figure(
            schematic.branch(f.shape),
            caption=(
                "Steam pipe with a branch of the same steel, dimensions in mm. The pressure acts "
                "on all inner faces, and the end faces carry the axial force of closed ends. The "
                "largest strains occur at the corner, where the two bores intersect. (a) Section "
                "through both axes. (b) Section across the pipe through the axis of the branch. "
                "(c) Hoop, radial and axial stress on an element of the wall at the bore, drawn as "
                "tension. At the bore $sigma_r = -p$."
            ),
            label="fig:branch",
        ),
        "### Discretisation error {#sec:mesh}",
        text(
            "The discretisation has two sources of error: the approximation of the geometry by the",
            "element faces, and the limited ability of the elements to represent the strain field.",
            "@tbl:mesh quantifies both for four meshes, each with elements $1 \\/ sqrt(2)$ times",
            "the size of the preceding one.",
        ),
        tb.figure(
            figures.mesh(paper),
            caption=(
                "Finite element mesh. (a) Modelled quarter, seen from inside, with the two "
                "symmetry planes in blue. The elements have curved faces. Within "
                f"{REACH:g} mm of the corner half of their edges are shorter than {near:.1f} mm; "
                f"the longest edge of the mesh is {longest:.0f} mm. (b) The same mesh at the "
                "corner of @fig:branch. The intersection of the bores is modelled as a sharp edge. "
                "(c) Change of the strains at the corner with the element size $h$, normalised by "
                "the size used in the analyses, and the value for $h -> 0$ by Richardson's "
                "extrapolation."
            ),
            label="fig:mesh",
        ),
        tables.mesh(f),
        text(
            "*Geometry.* The distance of the curved element faces from the exact bore is at most",
            f"{sig(1000 * f.study_mesh['distance from the bore'], 1)} µm, on a radius of 80 mm,",
            "and the volume differs from that of the finest mesh by",
            f"{f.volume_error} parts in a million. The geometrical error is negligible.",
        ),
        text(
            "*Elastic strain.* Remote from the branch the pipe is a closed tube. Lamé's equations",
            f"give its mean hoop strain as {sig(f.lame, 4)} %. The model gives",
            f"{sig(f.study_mesh['elastic'][FAR], 4)} %.",
        ),
        text(
            "*Creep strain.* This is the governing error. The strain at the corner in the",
            "reference solution increases with mesh refinement, because creep is concentrated in a",
            "small zone. Between the mesh used in the analyses and the finest mesh it increases by",
            f"{f.rise} %. The change between successive meshes decreases by factors of",
            f"{sig(corner.factors[0], 2)} and {sig(corner.factors[1], 2)}. With the smaller of",
            "these factors, which is the conservative choice, the extrapolation gives",
            f"{sig(corner.limit, 3)} % for the hoop strain and {sig(crept.limit, 3)} % for the",
            "accumulated creep strain. The results of the mesh used in the analyses are",
            f"{sig(corner.short, 1)} % and {sig(crept.short, 1)} % below these values. The bounds",
            "change with the mesh in the same proportion: over the meshes for which the bound was",
            "computed, its ratio to the reference solution changes by less than",
            f"{f.ratio_moves} %. Remote from the branch the strain differs by only {f.far_moves} %",
            "between the meshes.",
        ),
        text(
            "The theorem does not cover this error. A bound for the body itself is obtained only",
            "if the discretisation error is added, and this error is computed here and not proved.",
        ),
        "### Comparison with CalculiX {#sec:calculix}",
        text(
            "The bounds were computed with a solver written for this work. The free finite element",
            "program CalculiX [@calculix] was used for comparison, with the same mesh and the same",
            "creep law. CalculiX integrates in time by the backward Euler method, whose error is",
            "proportional to the step size. This error was eliminated by extrapolation from",
            "analyses with two step sizes. For the reference solution this gives a corner strain",
            f"of {sig(f.by_calculix[AT_CORNER], 5)} %, compared with",
            f"{sig(f.row(1.2, AT_CORNER)['middle run'], 5)} % by the present solver.",
        ),
        "### Bounds for the pipe {#sec:bounds}",
        text(
            "In @fig:bounds and @tbl:pipe the bounds are compared with solutions for materials in",
            "the band: the reference solution, the fast solution, distributions of the upper and",
            "the lower creep rate over the elements computed with CalculiX, and the most adverse",
            "material found.",
        ),
        tb.figure(
            figures.bounds(f),
            caption=(
                "Strains in the pipe of @fig:branch after 5 000 hours at 30 MPa, divided by the "
                "strain of the reference solution, for data within a factor $F$ of 1.2 and 2. The "
                "strains in percent are given in @tbl:pipe. For the finite element model the "
                "value for every "
                "material in the band is proved to lie to the left of the bound. Three "
                "distributions of the upper and the lower creep rate over the elements were "
                "computed with CalculiX."
            ),
            label="fig:bounds",
        ),
        tables.pipe(f),
        text(
            f"For $F = 1.2$ the bound is {span(f.pipe_excess[1.2])} % above the most adverse",
            f"material found, and for $F = 2$ it is {span(f.pipe_excess[2.0])} % above. Without",
            f"optimisation it is {span(f.pipe_excess_without_search[1.2])} % and",
            f"{span(f.pipe_excess_without_search[2.0])} % above. The bound is therefore close for",
            "narrow scatter, and less close for wide scatter at a corner, where creep is most",
            "concentrated. The optimisation was terminated after a fixed number of steps. Part of",
            "the difference may be due to the most adverse material found, which also results from",
            "a search and need not be the maximum.",
        ),
        text(
            "Three further observations are made. First, *the fast solution is non-conservative",
            "for this component*: at the corner the hoop strain of the most adverse material found",
            f"exceeds it by {f.beyond_fast[1.2]} % for $F = 1.2$ and by {f.beyond_fast[2.0]} % for",
            "$F = 2$.",
            "Creep in some elements relieves the corner, and a material with a low creep rate in",
            "these elements and a high creep rate in the others gives a larger strain at the",
            "corner. Second, a single CalculiX solution for the middle of the band is sufficient",
            "for a bound without a further solver, although this bound is less close (@tbl:pipe,",
            "last column). Third, all CalculiX solutions with distributions of the upper and the",
            "lower creep rate lie below the bounds, as required by the theorem.",
        ),
    ]
