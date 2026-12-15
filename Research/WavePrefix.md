# Moving the last issue to its earliest legal start

## Remove an entire range search

Let a feasible partition of a nonempty prefix ending at e use
mode m on its final interval [i,e). The
[boundary theorem](WaveLimits.md) gives L ≤ i where L is the
earliest legal start for m and e. Truncate the prior partition
to length L, then use the same mode on [L,e).

[WavePrefix](../RCompress/Algorithms/Waves/WavePrefix.lean) proves this with an important intermediate fact.
`Schedule.truncate` returns a partition whose sequence of **modes**
is a prefix of the original mode sequence. Its last width may have
changed. Every clipped nonempty issue remains legal. The argument
also handles L = 0, removing all earlier work. For any nonnegative
integer price attached to the mode alone, the new prefix costs
no more. `relocate` gives one replacement that works simultaneously
for *all* such prices. This is stronger than just preserving a
particular weighted optimum.

The result is a reduction in candidate starts, given the
endpoints. There is no execution-speed claim. A fee depending on
the active lane count, a preceding mode, an alignment or a reset
state requires its own proof. The replacement can increase the
charge of the final issue under a width-sensitive price.

## Checks and use

[WPrefixStudy](../WPrefixStudy.lean) enumerates the mixed-mode partitions of the ternary
[oracle](WaveOracle.md) through length five. It constructs the
shortened prefix directly and executes the resulting plan.
At length five there are 162,315 partitions. The final issue
grows in 138,750 cases, removing at least one earlier issue in
130,194 of them. The three test prices count issues, stages and
nominal width plus two times stages. Reproduce [WPrefix](Data/WPrefix.csv) with `lake exe WPrefixStudy | cmp - Research/Data/WPrefix.csv`.

At each endpoint consider one predecessor per mode. Store a
predecessor index and mode for each retained answer. This replaces
a scan over all possible starts for that mode. The validity of
repeated elimination follows by induction on the target length.
