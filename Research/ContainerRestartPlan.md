# Optimal runs by an exact cut recurrence

The [opening-fee identity](ContainerRestartFees.md)
allows a shortest-path recurrence. Number blocks
from zero, and let F(i) be the minimum sum of
opening fees for the first i blocks. With maximum
chain depth D > 0 and start fee p(j),

    F(0) = 0
    F(i) = min { F(j)+p(j) | max(0,i−D) ≤ j < i }.

The payload term is constant over subdivisions.
The recurrence must account for the first opening
as well as subsequent resets. External cap, depth
and number of runs remain outside the size model.

## Implementation proof

[TileRestartPlan](../RCompress/Formats/Container/TileRestartPlan.lean) appends a candidate for the new position
from the previous optimal solution. It removes
older starts whose age would exceed D. Each
candidate carries a predecessor history and a
total price. `Pool` requires both a genuine
optimal prefix behind every candidate and
coverage of every permitted last run start.
`optimal` splits an arbitrary competitor at
its final run and uses that coverage to prove
minimality. The transition preserves the pool
and the reconstructed groups concatenate to the
original list.

For a valid reverse-coded block list the proof
transfers the fee minimum to actual rank and
directory bits. The reference solver scans the
active candidates on each update. At most D
different starting positions are eligible. The
straightforward cost is O(nD) candidate visits
for n blocks, with list slicing during witness
reconstruction charged separately. A port can
store predecessor indices rather than copying
whole partition lists.

## Replay

[TOptStudy](../TOptStudy.lean) builds cuts from independent boundary masks
and measures their fully emitted lengths. It checks
0–7 blocks, all binary leading-tile patterns, four
depths and three caps. All 3,060 queries agree,
including 1,044 ties. Each selected stream also
decodes to its original plan with the supplied
trailing bits. The proof concerns the supplied
ordered block sequence. A different cap or a
different initial block partition changes its
objective.

Replay [TOpt](Data/TOpt.csv) with `lake exe TOptStudy | cmp - Research/Data/TOpt.csv`.
