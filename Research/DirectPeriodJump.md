# A whole-copy jump across a live issue

## One special prefix, then a steady capacity

Let o > 0 be the current occupancy, w > 0 the issue width, d > 0
the original distance and n the length. At a feasible cap c set

    f = max(min(w,d)−o,0)
    K = min(w, d floor(c/d)).

If n ≤ f there is no issue charge and the terminal occupancy
is o+n. Otherwise let j=n−f−1. Charge ⌊j/K⌋+1 and set occupancy
to 1+(j mod K). Only a bounded number of integer operations
are needed per match. There is no loop over its changing
distances or over its individual bytes.

The existing open issue cannot reach a second period because
o is positive. The first f bytes fit, then a nonempty remainder
forces a new issue within the original first period. After that
new issue starts, occupancy never exceeds the local output
offset i. At every subsequent position the periodic seed
distance is strictly greater than i. Hence clipping the steady
distance by the seed cannot affect the capacity test. `suffix`
in [PeriodJump](../RCompress/Algorithms/Waves/PeriodJump.lean) inducts on that invariant. `transfer_eq` combines the
prefix with the [constant-run calculation](DirectJump.md).
A closed initial state uses o=w, never zero.

## Validation and transfer

[DPeriodStudy](../DPeriodStudy.lean) checks 80,271 combinations at eleven widths against
both full operands and the run consumer. It also compares
the original raw distance. The maximal stream costs strictly
fewer issues in 23,991 cases. Substituting the isolated-match
constant K throughout loses the prefix condition and gives
15,327 incorrect issue counts and 32,321 incorrect carry states.
Reproduce [DPeriod](Data/DPeriod.csv) with `lake exe DPeriodStudy | cmp - Research/Data/DPeriod.csv`.

This shortcut is for direct scheduling only. Generate the real
operand distances to execute bytes. In a future implementation
guard the subtraction for f and test the free case before
forming j. Use a common quotient and remainder operation where
available. Actual division latency and issue overhead require
independent validation.
