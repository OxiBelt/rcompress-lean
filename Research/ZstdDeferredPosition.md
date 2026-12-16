# Compose the offset ledger with the compact machine

## A deterministic transition

Pair the compact delayed-length and header position with
the [three-entry ledger](ZstdDeferredBound.md). Execute
the existing transition once, subtract its
[known explicit offset fee](ZstdDeferredTerminal.md) and
add only newly settled entry costs. Add the remaining
fees on closure under the actual initial anchor.

[DeferredPosition](../RCompress/Formats/Zstd/Reverse/DeferredPosition.lean) proves the state projection and local payment
equation. Offset substitution leaves the length classes,
pending literal count and residual header key unchanged.
The two components recognize the last command in
the same circumstances. Only the base machine tracks
the exact length count.

[UPositionStudy](../UPositionStudy.lean) compares both state projections and the marker
on ten path lengths, two literal modes and 73 seeds.
Every 64-token specimen fills three entries. Reproduce
[UPosition](Data/UPosition.csv) with `lake exe UPositionStudy | cmp - Research/Data/UPosition.csv`. The recorded bit sums exclude final
closure. Smaller running totals do not by themselves
mean smaller outputs.
