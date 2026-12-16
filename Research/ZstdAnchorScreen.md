# Screen parses by strictly better feasible prices

## Do not compare two optimistic prices

Use explicit Pareto parses as feasible upper witnesses.
For each candidate use the [strengthened floor](ZstdAnchorEvidence.md)
and its direct minimum issue count. Discard only if
some incumbent is no worse in either coordinate and
strictly better in at least one. [AnchorScreen](../RCompress/Formats/Zstd/Reverse/AnchorScreen.lean) proves safety.
An optimum cannot pass through a strictly worse lower
bound, and the explicit incumbents themselves survive
because their own optimistic prices are no higher.

Every rejection therefore has a surviving witness.
No cyclic appeal to the price of a later discarded
candidate is needed. Exact ties stay in the set so that
a downstream experiment can inspect all efficient
parses, including alternatives at a common price.

## The failing example revisited

On the [15-byte witness](ZstdOffsetTradeWitness.md)
at width eight, the old stage kept three parses. The
new test keeps five, including both discarded winners.
Across the 20 requests in [YScreen](Data/YScreen.csv) it discards 3,406 of
3,460 inputs to the assignment stage, keeping 54
including 42 optimal parses. All 54 settle by certificate.
Reproduce with `lake exe YScreenStudy | cmp - Research/Data/YScreen.csv` from [YScreenStudy](../YScreenStudy.lean).

Computing the upper frontier and lower prices takes
work. The prototype enumerates the parse set and may
repeat scans. These candidate counts cannot establish
overall complexity savings. Reuse an existing feasible
frontier and charge its construction in a future design.
