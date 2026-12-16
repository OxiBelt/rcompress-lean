# A safe unequal-key continuation order

## Why lifting is safe

The [pending comparison](ZstdPendingPrices.md) quantifies
over the earlier literal count through the current coordinate.
Prepending a literal decreases the coordinate by one and
increments every count to be tested, so all requests were
already covered. When adding a copy and the suffix has a
later sequence, use both suffix labels at p=0. The [predefined
FSE comparison](FSEGap.md) is monotone under the same earlier
sequence, including every legal literal count of the new one.
The graph size and minimum match length ensure those symbols
are valid. With no later sequence, both suffixes must be the
same literal ending of the input.

[PendingOrder](../RCompress/Formats/Zstd/Joint/PendingOrder.lean) combines this argument with the independent direct
comparison. The new order preserves every same-key comparison,
and at the beginning of the block it compares exact final costs.

## Why an immediate test loses

Start with eight zero bytes. One parse uses a literal and
distance-one matches of lengths four and three. Another uses
three literals and a distance-one match of length five.
The isolated bit prices are 42 and 43. Adding twelve leading
literals changes them to 140 and 139. `reversal` checks the
original byte-equivalent parses and both charge comparisons.
This excludes pruning solely by an isolated bit difference.

## Controls

[ZOrderStudy](../ZOrderStudy.lean) prunes each already computed reference row in isolation.
It checks 25,376 pending counts against actual grouping.
Across 15 controls, 3,442 labels reduce to 384. The reduction
is strict at 117 positions. Reproduce [ZOrder](Data/ZOrder.csv) with `lake exe ZOrderStudy | cmp - Research/Data/ZOrder.csv`.
This does not price the cost of building the initial rows
or scanning outstanding counts.
