# A monotone lower endpoint for every legal start

## Rebase the dependency graph

Use the [predecessor representation](WaveSeparation.md) of the
entire output program. For a candidate issue covering the half-open
slice [s,e), a global one-based position i becomes i−s inside the
issue. Earlier positions collapse to zero by truncated subtraction.

[WaveLimits](../RCompress/Algorithms/Waves/WaveLimits.lean) proves a commuting law. Taking k predecessors locally is the
same as taking k predecessors globally and subtracting s, saturating
at zero. Reading a prefix ending at e leaves all those dependencies
unchanged. Hence local readiness requires P^k(i) ≤ s for every
s < i ≤ e. Since P never increases an index, the same condition
already holds for i ≤ s. We can take the maximum over a prefix
without reference to the unknown start.

## Boundary

For a mode of width w and r substitution stages put k = 2^r.
Using natural differences, define

    H(e) = max { P^k(i) | 0 ≤ i ≤ e }
    L(e) = max(e−w,H(e)).

`interval` proves that a start is legal exactly when L(e) ≤ s < e.
The boundary is nondecreasing in e. Positive width and successful
scalar execution imply L(e) < e for every nonempty prefix. Width
zero admits no nonempty issue. `smaller` proves closure under taking
nonempty subintervals. Increasing width and stage allowance together
can only lower L.

## Evidence and costs

[WLimitsStudy](../WLimitsStudy.lean) tries all 528 nonempty intervals of each 32-byte example.
It compiles the isolated operations afresh and supplies the exact
committed prefix before checking the gather. On the mixed token
pattern at width 32 the number of successes grows from 68 to 126,
269, 423 and 528 as the stage budget rises from zero through four.
Reproduce [WLimits](Data/WLimits.csv) with `lake exe WLimitsStudy | cmp - Research/Data/WLimits.csv`.

The endpoint definition is a proof reference. Calling it separately
for each e would rescan prefixes. `grow` reduces the update to a
constant number of scalar operations **given** the new ancestor.
A planner must also pay for computing that ancestor. Subsequent
work addresses both the recurrence over starts and its storage.
