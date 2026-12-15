# Fusing the relative sweep with schedule reconstruction

## Inputs to the recurrence

The [relative engine](WaveBoundaryEngine.md) reports a vector
of mode and maximum legal suffix length pairs. If the length
is zero, skip the mode. Otherwise extend the earlier answer
at that age by this issue. The earlier answer can be looked up
by subtracting the relative length from the current table size,
which includes the empty prefix.

[ScheduleTable](../RCompress/Algorithms/Waves/ScheduleTable.lean) proves `fusion` for a generic downstream update. The
weighted and partial-order instances then prove equality of
whole arrays, a stronger check than final objective equality.
The input order, mode order and choice among ties all survive.
The preflight plus replay interface `Local.replay` is proved
equal to the bounded scalar result. The comparison with the
independent [Pareto specification](WaveFrontier.md) needs no
scalar weights.

## Costs and implementation boundary

The streaming update avoids rescanning ancestors for the
prefixes. With d computed levels and M modes, each byte has
one raw distance, d level updates and M boundary updates. The
weighted recurrence tries at most M extensions. The Pareto
version can have multiple labels per extension and an additional
pruning cost. Both retain a complete prefix table for traceback.
A price-only service can use less state but cannot recover all
earlier cuts from a final price.

A port should keep the source of a candidate immutable while
extending a row. Charge reconstruction, descriptor expansion,
copy-on-write and allocation separately from the scalar counts.
The exact equality theorem includes duplicated menu entries.

## Checks

[WTableStudy](../WTableStudy.lean) tests empty, zero-width, duplicate, mixed-width and
dyadic menus. It compares entries including all reversed paths
on 57,240 rows, with 42,951 labels across the Pareto tables.
There are 1,368 successful final weighted selections. Reproduce
[WTable](Data/WTable.csv) with `lake exe WTableStudy | cmp - Research/Data/WTable.csv`.
