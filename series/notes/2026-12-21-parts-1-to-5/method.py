"""The method of the series, as the note describes it: why a proof assistant, twelve steps in one
figure, and how far each step can be trusted."""

from __future__ import annotations

import tabard as tb
from matplotlib.patches import FancyBboxPatch
from paperkit import KIT

TOOL = (
    "**Why it suits this work.** In this series an AI model writes the Lean proofs, and Lean "
    "checks them. Only a proof that Lean accepts is counted, so the AI model does not have "
    "to be trusted [@hubert2025]. AI laboratories now use this approach on open problems in "
    "mathematics. In October 2026 OpenAI released 722 manuscripts that claim solutions to "
    "long-standing problems. They include partial results on three Millennium Prize "
    "problems: the Riemann hypothesis, the Birch and Swinnerton-Dyer conjecture and the "
    "Hodge conjecture. A month earlier OpenAI had claimed a solution to a form of a fourth, "
    "the Navier-Stokes problem. About half of the manuscripts came with proofs checked by "
    "Lean [@wikiopenai2026]. Mathematicians are still assessing these claims, and OpenAI "
    "vouches only for the results that Lean checked. Even for those, people must confirm "
    "that each formal statement says what its paper claims, and some statements say less. "
    "The mathematics of creep assessment is far simpler than these problems. The hard part "
    "is the same: the assumptions have to be stated exactly, and the method forces that."
)
CAPTION = (
    "The procedure of the series. Dashed lines show where the work goes back to an earlier "
    "step. If the answer at step 12 is no, the work returns to step 2."
)
TRUST = (
    "**How far to trust each step.** The steps differ in how far they can be trusted. A "
    "theorem (steps 7 and 8) is true for the model exactly as it is stated, and each "
    "statement can be read in its Lean text in the repository. Computer algebra, numerical "
    "solvers and test data (steps 3, 4, 6, 9 and 10) can each be wrong, so anything that "
    "rests on them is labelled *computed* or *observed* and never *proved*. Judgement "
    "(steps 1, 2, 5 and 12) stays with the engineer. Lean proves statements about the model "
    "and not about the material. It cannot settle whether a creep law fits the steel, "
    "whether a formal statement means what an engineer would take it to mean, or whether a "
    "result is new."
)

INK = "#111111"
MUTED = "#3F4650"
# How far each kind of step can be trusted: (fill, outline, outline width in points).
JUDGEMENT = ("#FBF1E3", "#9A5B00", 0.9)
COMPUTED = ("#F1F2F4", "#5E6672", 0.9)
CHECKED = ("#E4EDF9", "#1F5FB8", 1.3)
RESULT = ("#FFFFFF", INK, 1.3)
LEGEND = (
    (JUDGEMENT, "human judgement"),
    (COMPUTED, "computed or measured: can be wrong"),
    (CHECKED, "machine-checked: certain, for the model"),
    (RESULT, "the result"),
)

# One column per stage: its heading, then its steps as (kind, title, further lines, narrow).
STAGES = (
    (
        "Pose the question",
        (
            (JUDGEMENT, "1. A simplifying assumption", ("in the assessment procedure",), False),
            (JUDGEMENT, "2. Model and assumptions", ("written out as equations",), False),
            (COMPUTED, "3. Computer algebra", ("derives a candidate result exactly",), False),
            (COMPUTED, "4. Numerical trials", ("try to break the candidate",), False),
        ),
    ),
    (
        "Prove it",
        (
            (
                JUDGEMENT,
                "5. Statement in Lean",
                ("every assumption explicit,", "nothing implied"),
                False,
            ),
            (COMPUTED, "6. AI writes a proof", (), True),
            (CHECKED, "7. Lean checks every step", (), True),
            (CHECKED, "8. Theorem", ("true for the model as stated",), False),
        ),
    ),
    (
        "Test it against the world",
        (
            (
                COMPUTED,
                "9. Independent solver",
                ("the full equations, also outside", "the theorem's assumptions"),
                False,
            ),
            (COMPUTED, "10. Published test data", (), False),
            (
                RESULT,
                "11. Limits of the assumption",
                ("where it holds, and", "where it breaks down"),
                False,
            ),
            (
                JUDGEMENT,
                "12. Engineering judgement",
                ("Does the model fit the plant?", "Is the statement what we mean?"),
                False,
            ),
        ),
    ),
)

SIZE = 7.6  # points, of the text in a box
LEFT, WIDTH, GUTTER = 0.03, 0.285, 0.045  # of the columns, as shares of the figure's width
TOP, BOTTOM = 0.895, 0.115  # between the headings and the legend
LINE_HEIGHT, PAD = 0.046, 0.020  # of a line of text and round it, as shares of the height
NARROW = 0.235  # width of a box with a title only, where a loop passes beside it
RULE = dict(color=MUTED, linewidth=0.8, solid_capstyle="butt")
HEAD = dict(arrowstyle="-|>,head_length=0.5,head_width=0.22", color=MUTED, linewidth=0.8)


def _path(ax, points, dashed=False):
    """A line through the points with an arrowhead at its end."""
    style = dict(RULE, linestyle=(0, (3, 2))) if dashed else RULE
    xs, ys = zip(*points[:-1], strict=True)
    ax.plot(xs, ys, **style)
    head = dict(HEAD, linestyle=(0, (3, 2))) if dashed else HEAD
    ax.annotate("", xy=points[-1], xytext=points[-2], arrowprops=dict(head, shrinkA=0, shrinkB=0))


def method(height: float = 0.49):
    """The figure, as wide as the text and `height` times as tall."""
    fig, _ = tb.chart(brand=KIT)
    width = fig.get_size_inches()[0]
    fig.clf()
    fig.set_size_inches(width, width * height)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    placed = {}  # step number -> (left, right, bottom, top)
    number = 0
    for column, (heading, steps) in enumerate(STAGES):
        x0 = LEFT + column * (WIDTH + GUTTER)
        centre = x0 + WIDTH / 2
        ax.text(centre, 0.955, heading, ha="center", va="center", fontsize=9, fontweight="bold")
        heights = [(1 + len(more)) * LINE_HEIGHT + 2 * PAD for _, _, more, _ in steps]
        gap = (TOP - BOTTOM - sum(heights)) / (len(steps) - 1)
        top = TOP
        for (kind, title, more, narrow), tall in zip(steps, heights, strict=True):
            number += 1
            fill, outline, weight = kind
            half = (NARROW if narrow else WIDTH) / 2
            ax.add_patch(
                FancyBboxPatch(
                    (centre - half, top - tall),
                    2 * half,
                    tall,
                    boxstyle="round,pad=0,rounding_size=0.008",
                    facecolor=fill,
                    edgecolor=outline,
                    linewidth=weight,
                    mutation_aspect=1 / height,
                )
            )
            y = top - PAD - LINE_HEIGHT / 2
            ax.text(centre, y, title, ha="center", va="center", fontsize=SIZE, fontweight="bold")
            for line in more:
                y -= LINE_HEIGHT
                ax.text(centre, y, line, ha="center", va="center", fontsize=SIZE, color=INK)
            placed[number] = (centre - half, centre + half, top - tall, top)
            top -= tall + gap

    def middle(step):
        left, right, bottom, top = placed[step]
        return (left + right) / 2, (bottom + top) / 2

    # Down each column.
    for step in (1, 2, 3, 5, 6, 7, 9, 10, 11):
        x, _ = middle(step)
        _path(ax, [(x, placed[step][2]), (x, placed[step + 1][3])])
    # From the foot of one column to the head of the next, up the gutter between them.
    for step in (4, 8):
        _, right, _, _ = placed[step]
        left = placed[step + 1][0]
        gutter = (right + left) / 2
        y_from, y_to = middle(step)[1], middle(step + 1)[1]
        _path(ax, [(right, y_from), (gutter, y_from), (gutter, y_to), (left, y_to)])
    # The two loops: a counterexample sends the model back, a rejected proof is written again.
    x = placed[4][0] - 0.02
    _path(
        ax,
        [
            (placed[4][0], middle(4)[1]),
            (x, middle(4)[1]),
            (x, middle(2)[1]),
            (placed[2][0], middle(2)[1]),
        ],
        dashed=True,
    )
    ax.text(
        x,
        (middle(4)[1] + middle(2)[1]) / 2,
        "counterexample",
        rotation=90,
        ha="center",
        va="center",
        fontsize=SIZE - 0.6,
        color=MUTED,
        backgroundcolor="white",
    )
    x = placed[7][1] + 0.022
    _path(
        ax,
        [
            (placed[7][1], middle(7)[1]),
            (x, middle(7)[1]),
            (x, middle(6)[1]),
            (placed[6][1], middle(6)[1]),
        ],
        dashed=True,
    )
    ax.text(
        x,
        (middle(7)[1] + middle(6)[1]) / 2,
        "rejected",
        rotation=90,
        ha="center",
        va="center",
        fontsize=SIZE - 0.6,
        color=MUTED,
        backgroundcolor="white",
    )

    # The legend, in one row under the columns.
    x = LEFT
    for (fill, outline, weight), label in LEGEND:
        ax.add_patch(
            FancyBboxPatch(
                (x, 0.022),
                0.022,
                0.034,
                boxstyle="round,pad=0,rounding_size=0.004",
                facecolor=fill,
                edgecolor=outline,
                linewidth=weight,
                mutation_aspect=1 / height,
            )
        )
        written = ax.text(
            x + 0.03, 0.039, label, ha="left", va="center", fontsize=SIZE - 0.4, color=MUTED
        )
        fig.canvas.draw()
        box = written.get_window_extent().transformed(ax.transData.inverted())
        x = box.x1 + 0.036
    return fig
