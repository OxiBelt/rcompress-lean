# Select matches only among supported edges

An unrestricted selector must represent every fitting edge. That
requirement is wasted for an edge with no possible coding offers.
Worse, picking an unsupported representative by a schedule-only
rule could remove a supported solution.

[GuardedSelector](../RCompress/Algorithms/Waves/GuardedSelector.lean) first filters for eligibility. Only the surviving edges can
represent one another. On this subset, coding and scheduling
simulation are unchanged. For the proof, append every missing silent
edge to the result. Each represents itself, restoring full coverage.
By [edge filtering](LZGuardedEdges.md) the appended portion generates
the empty list. This auxiliary selector need never be built at run
time.

[JPickerStudy](../JPickerStudy.lean) checks all covered edges and compares ordered expansions on
three books, three widths and four history budgets. In the width-four
example the auxiliary list has 618 entries across positions, versus
39 in the executable list. Reproduce [JPicker](Data/JPicker.csv) with `lake exe JPickerStudy | cmp - Research/Data/JPicker.csv`.

The generic selector uses pairwise pruning, potentially quadratic in
the number of enabled matches. The counts here do not price those
tests. Edge substitution guarantees coverage, while order preservation
requires separately proving how equal-price matches are chosen.
