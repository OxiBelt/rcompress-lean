# The exact count-window cache frontier

The [mixed inverse](ContainerTileLookup.md) needs
one predicted count window. It can start at zero
or reconstruct from a table of saved windows. Let
the worst allowed charge be T, a backward step cost
B and a forward step cost F, both positive. The
service radii are b = ⌊T/B⌋ and f = ⌊T/F⌋.

## Sharp capacity

[TileAnchors](../RCompress/Formats/Container/TileAnchors.lean) proves that the predictor can issue every
target from four through 103. The proof supplies a
witness index from half-bucket boundaries for each
target. One stored window covers at most b+f+1
targets under the stated operation model. The
distinct target list must fit in the concatenated
covered regions, even if some overlap or fall outside
the domain. The minimum number of windows is therefore

    1 + floor(99 / (b+f+1)).

It is attained by partitioning the targets into
consecutive groups of b+f+1 starting at four. In
each group cache the first target plus b, clipping
at 103 for the last group. Query the group by a
single integer quotient. `frontier` proves that the
efficient pairs are exactly this minimum at zero
or at a strict decrease from the preceding T.

The lower bound assumes starting from one retained
window and making adjacent steps. Other algebraic
jump methods, free constants, shared work across
queries and compressed seeds have different costs.
The primary objectives are window count and maximum
delay, with no claim to minimize the sum of delays
among equal optima. The table price uses 32 bytes
of count data per window and omits indexing and
allocator overhead.

## Evidence

[TAnchorStudy](../TAnchorStudy.lean) enumerates actual reachable intervals under
each tariff and solves the remaining interval cover
by dynamic programming. It checks every delay from
zero through the first one-window solution. At equal
unit charges there are 14 Pareto points. Four windows
guarantee 12 steps and eight guarantee six. At
backward charge four and forward charge seven, the
one-window optimum requires 252 units. Choose the
tariff and space allowance for the intended workload.

Replay [TAnchor](Data/TAnchor.csv) with `lake exe TAnchorStudy | cmp - Research/Data/TAnchor.csv`.
