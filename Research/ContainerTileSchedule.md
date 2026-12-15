# Minimum-count cuts for long rank histories

A [one-word mixed checkpoint](ContainerTileAggregate.md)
cannot preserve an unbounded history. Larger natural
indices have attractive density but increasingly
wide arithmetic. Consider a sequence of independent
slots. Each describes consecutive whole tiles with
combined extent at most C. Here C ≥ 4 so every
individual tile fits.

## Longest fitting cut

[TileSchedule](../RCompress/Formats/Container/TileSchedule.lean) tracks the number of opened slots and the
extent used in the current one. Start a new slot
only if the next tile would exceed C. The emitting
version accumulates the current tiles in reverse
order and reverses the group exactly once before
returning it. Flattening the groups recovers the
input, and no emitted group is empty.

A cursor leads another if it has opened fewer
slots, or if counts agree and it has used no more
of the last slot. The next-tile operation preserves
this order. Compared with beginning a fresh slot
before each group of any feasible partition, the
greedy cursor therefore opens no more slots.
The proof permits arbitrary alternative cuts and
does not require all minimum partitions to coincide.

Every nonfinal group uses at least C−3 bytes of
extent. Otherwise the next tile would fit. The
final group, if present, uses at least one. Hence
the count is at most ceil(N/(C−3)) for total
extent N. Increasing the cap cannot increase the
minimum count. This does not yet compare storage
when different caps imply different widths.

## Oracle

[TScheduleStudy](../TScheduleStudy.lean) independently enumerates every ordered
cut by either starting a new first group or joining
the first tile to its successor. It checks the
expected number of choices from the inter-tile
boundaries, filters by cap and takes the minimum.
Through 14 tile bytes it examines 81,434 ordered
plans. All 7,839 workload and cap pairs agree,
including 3,024 with multiple best plans.

Replay [TSchedule](Data/TSchedule.csv) with `lake exe TScheduleStudy | cmp - Research/Data/TSchedule.csv`.
