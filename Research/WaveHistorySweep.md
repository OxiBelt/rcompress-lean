# A complete mixed-token history sweep

## Execution

Run the [class walk](WaveHistoryEvents.md) at the widest advertised
mode, starting at the mandatory distance and stopping at the allowed
ceiling. At each representative regenerate the real operands,
compute the rolling exact schedule frontier, then keep the
[adjacent difference](WaveHistoryFrontier.md). Each output label
includes a maximum distance, a schedule price and reversed tasks.

[HistorySweep](../RCompress/Algorithms/Waves/HistorySweep.lean) proves the remaining-range invariant `tail`. An efficient
point at the current representative is characterized by the
difference filter. Points strictly before the next boundary are
impossible. The previous-row property holds at the next boundary.
At the initial call lower costs are excluded by the mandatory
distance. `exact` gives the full membership theorem. `correct`
recovers the actual charged distance, price and byte execution
for each returned label, independently of membership completeness.

Call on a preflighted source. The input ceiling may be below the
required distance, in which case the answer is empty. Respect the
format window separately. The width bound only determines how
many distinct signatures need a scheduler run.

## Independent comparison

[WSweepStudy](../WSweepStudy.lean) enumerates every permitted operand stream and every legal
partition on short mixed examples, charging actual demand and
testing pairwise dominance. It repeats the test with three
separate metrics. Alongside total and peak forwarding stages,
a two-resource model charges preparation time 1+r, then serial
issue time equal to the chosen width after both preparation and
the previous issue finish. Both timestamps increase monotonically
and ordering can affect the final timestamp. These are illustrative
units, with no profiling claim.

The 56 parse and ceiling combinations, including empty and
infeasible controls, give 656 programs. Across the three metrics
the oracle scores 328,143 plans, 2,463 different prices within
their respective workloads and 268 surviving labels. All
survivors replayed. Reproduce [WSweep](Data/WSweep.csv) with `lake exe WSweepStudy | cmp - Research/Data/WSweep.csv`. Keep the
individual frontiers separate when applying a hardware model.
