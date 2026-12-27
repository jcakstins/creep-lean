"""Section 7: the bounds on finite element models, the mesh and the comparison with CalculiX."""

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
        "## Finite element models {#sec:fe}",
        text(
            "The theorems hold for the finite element model as it stands. Here we compute the",
            "bounds, ask how close they are, and measure what the mesh adds. The creep law in the",
            "middle of each band is Norton's, $dot(macron(epsilon)) = A macron(sigma)^n$, and the",
            "band runs from $1 \\/ F$ to $F$ times that. The *worst material found* is a run of a",
            "material in the band, by step 2 of @sec:recipe. The true maximum over the band is",
            "therefore at least its value and at most the bound. So the distance between the two",
            "is the most by which the bound can be too high.",
        ),
        "### A section and a plate {#sec:section}",
        text(
            "The first model is a beam section of six equal fibres in tension with a little",
            "bending, with $n = 5$. The second is a plate with a hole, a quarter of it cut into",
            f"{f.plate} with four nodes, also with $n = 5$. @tbl:close gives the results. For",
            "narrow scatter the bound is almost exact. For $F = 2$, where the fastest metal creeps",
            f"four times as fast as the slowest, it is at most {percent(max(f.close_excess))} %",
            "above a material that exists. At the least stressed face the fast run misses that",
            f"material by a factor of {sig(f.least, 2)}.",
        ),
        tables.close(results),
        "### A steam pipe with a branch {#sec:pipe}",
        text(
            "@fig:branch shows the part. Its law is fitted to the least creep rates of the steel",
            f"X20Cr13 at 500 °C of @sec:relaxation: $n = {f.pipe['exponent']:.2f}$ and a rate of",
            f"{f.pipe_rate} per hour at 240 MPa. It is loaded for 5 000 hours at 30 MPa. By",
            f"symmetry a quarter is modelled, with {f.elements} tetrahedra of ten nodes and",
            f"{f.unknowns} unknown displacements. We ask for three quantities: the mean hoop",
            "strain at the corner, the mean equivalent creep strain accumulated there, which over",
            "the ductility is the creep damage, and the mean hoop strain of the pipe far from the",
            "branch. The mean at the corner has the weight $(1 - (r \\/ R)^2)^2$ at the distance",
            "$r < R = 16$ mm from the corner. This weight falls smoothly to zero, so that the mesh",
            "does not decide which points count.",
        ),
        tb.figure(
            schematic.branch(f.shape),
            caption=(
                "A steam pipe with a branch of the same steel, in mm. The pressure acts on all "
                "inner faces, and the cut ends carry the pull of closed ends. The largest strains "
                "are at the corner, where the two bores meet. (a) Section through both axes. (b) "
                "Section across the pipe through the axis of the branch. (c) The hoop, radial and "
                "axial stress on a piece of the wall at the bore, drawn as tension. At the bore "
                "$sigma_r = -p$."
            ),
            label="fig:branch",
        ),
        "### How fine must the mesh be? {#sec:mesh}",
        text(
            "A mesh can be wrong in two ways: its faces miss the true shape, and its elements are",
            "too stiff to follow the strain. @tbl:mesh measures both on four meshes, each with",
            "elements $1 \\/ sqrt(2)$ times the size of the one before.",
        ),
        tb.figure(
            figures.mesh(paper),
            caption=(
                "The mesh. (a) The quarter that is modelled, seen from inside, with the two cuts "
                "in blue. The part goes on beyond them by symmetry. The elements have curved "
                f"faces. Within {REACH:g} mm of the corner half of their edges are shorter than "
                f"{near:.1f} mm; the longest of all is {longest:.0f} mm. (b) The same mesh at the "
                "corner "
                "of @fig:branch. The edge where the bores meet is sharp, by choice of the shape. "
                "(c) The change of the strains at the corner with the size $h$ of the elements, "
                "over their size in the study, and the value for $h -> 0$ by Richardson's "
                "extrapolation."
            ),
            label="fig:mesh",
        ),
        tables.mesh(f),
        text(
            "*Shape.* The curved faces of the elements lie at most",
            f"{sig(1000 * f.study_mesh['distance from the bore'], 1)} µm from the true bore, on a",
            "radius of 80 mm, and the volume differs from that of the finest mesh by",
            f"{f.volume_error} parts in a million. The error of shape does not matter here.",
        ),
        text(
            "*Elastic strain.* Far from the branch the pipe is a closed tube. Lamé's equations",
            f"give its mean hoop strain, {sig(f.lame, 4)} %. The model gives",
            f"{sig(f.study_mesh['elastic'][FAR], 4)} %.",
        ),
        text(
            "*Creep strain.* This is what decides. The corner strain of the middle run rises as",
            "the elements shrink, because creep concentrates in a small zone. Between the mesh of",
            f"the study and the finest it rises by {f.rise} %. From mesh to mesh the change",
            f"becomes {sig(corner.factors[0], 2)} and then {sig(corner.factors[1], 2)} times",
            "smaller. With the smaller of these factors, the cautious choice, the extrapolation",
            f"gives {sig(corner.limit, 3)} % for the hoop strain and {sig(crept.limit, 3)} % for",
            f"the accumulated creep strain. The mesh of the study is {sig(corner.short, 1)} % and",
            f"{sig(crept.short, 1)} % below them. The bounds move with the mesh in the same",
            "proportion: over the meshes the ratio of bound to middle run changes by less than",
            f"{f.ratio_moves} %. Far from the branch the strain differs by only {f.far_moves} %",
            "between the meshes.",
        ),
        text(
            "The theorem does not cover this error. For the body itself the bound must be raised",
            "by the error of the mesh, which is measured here and not proved.",
        ),
        "### An independent program {#sec:calculix}",
        text(
            "The bounds come from a solver written for this work. CalculiX [@calculix], a free",
            "finite element program, was given the same mesh and the same law. CalculiX takes time",
            "steps by the backward Euler method, whose error halves with the step. From runs with",
            "two step sizes we remove it. The middle run then gives a corner strain of",
            f"{sig(f.by_calculix[AT_CORNER], 5)} %, and our solver",
            f"{sig(f.row(1.2, AT_CORNER)['middle run'], 5)} %.",
        ),
        "### The bounds {#sec:bounds}",
        text(
            "@fig:bounds and @tbl:pipe set the bounds beside materials that exist: the middle run,",
            "the fast run, mixtures of fast and slow elements run by CalculiX, and the worst",
            "material found.",
        ),
        tb.figure(
            figures.bounds(f),
            caption=(
                "The pipe of @fig:branch after 5 000 hours at 30 MPa, for data within a factor $F$ "
                "of 1.2 and 2. Every material in the band is to the left of the bound, by proof. "
                "CalculiX ran three mixtures of fast and slow elements."
            ),
            label="fig:bounds",
        ),
        tables.pipe(f),
        text(
            f"For $F = 1.2$ the bound is {span(f.pipe_excess[1.2])} % above the worst material",
            f"found, and for $F = 2$ it is {span(f.pipe_excess[2.0])} % above. Without the search",
            f"it is {span(f.pipe_excess_without_search[1.2])} % and",
            f"{span(f.pipe_excess_without_search[2.0])} % above. So the bound is close for narrow",
            "scatter and loose for wide scatter at a corner, where creep is most concentrated. The",
            "search was stopped after a fixed number of steps, and part of the distance may lie in",
            "the worst material found, which is a search as well.",
        ),
        text(
            "Three things are worth a remark. First, *the fast run is not safe here*: at the",
            f"corner the worst material exceeds it by {f.beyond_fast[1.2]} % for $F = 1.2$ and by",
            f"{f.beyond_fast[2.0]} % for $F = 2$. Creep in some elements relieves the corner. A",
            "metal that is slow in those elements and fast in the others strains it more.",
            "Secondly, one run of CalculiX with the middle of the band is enough for a bound",
            "without any further solver, though a looser one (@tbl:pipe, last column). Thirdly,",
            "all runs of CalculiX with mixtures of fast and slow elements stay below the bounds,",
            "as they must.",
        ),
    ]
