# Counting command work across changing ceilings

## Instrument the path, not just its length

Each decision along the [folded search](WaveBandProbes.md) can
use a different cap. The number of constant-distance runs need
not be the same at successive probes. [ProbeTrace](../RCompress/Algorithms/Waves/ProbeTrace.lean) follows the actual
branches, emitting a midpoint before following the chosen
subinterval. The next interval excludes that midpoint on both
branches. `trace_spec` proves the range, uniqueness and count.
The instrumentation need not be carried by a release planner.

For a feasible cap c, count one visit per literal and
min(⌊c/d⌋,⌈n/d⌉) per positive copy using the run counter.
`number` proves equality with the consumer count and `total`
sums over the entire trace. Count each position even if an
unavailable menu lets the price fold short-circuit. The
experiment uses positive-width modes and preflighted sources.

## A cost crossover

Let P be copy-byte positions and R the corresponding run visits
summed across the actual trace. Equal literal and consumer costs
cancel. At per-byte address cost A and per-run setup cost S,
the grouped path wins exactly when RS < PA. [WTraceStudy](../WTraceStudy.lean) sets A=1
and S=3 for sensitivity, with no claim these are hardware prices.
Across 864 queries the model favours grouping in 419, per-byte
generation in 229 and neither in 216. Literal-only cases tie.

There are 2,005 probes, 131,058 byte positions and 27,115 commands.
Removing the 7,302 literal occurrences leaves 123,756 copy positions
and 19,813 copy runs. These aggregates are useful for accounting
but cannot select a universal strategy. Reproduce [WTrace](Data/WTrace.csv) with `lake exe WTraceStudy | cmp - Research/Data/WTrace.csv`.
Per-command dispatch, token rescans, arithmetic width and memory
availability can move the crossover.
