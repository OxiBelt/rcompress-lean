# Restoring a mixed index from one window

The [two-bit predictor](ContainerTilePredict.md)
selects j or j+1. A separate table for every
cumulative offset would add a memory dependency
before inverse ranking. Instead use the lagged
window for j to supply both values.

[TileLookup](../RCompress/Formats/Container/TileLookup.lean) rejects the unused upper interval. Indices
below four directly produce that many padding tiles.
Otherwise request the predicted register window.
The [live-window identity](ContainerTileMixed.md)
gives O(j). The last lane gives A(j). Add them
to form O(j+1). If the index precedes the boundary,
subtract O(j) and reuse the current window. Otherwise
subtract O(j+1) and shift the register once. The
local rank fits 64 bits in either case. Backward
decoding can start immediately.

## Why the window provider is a parameter

`Lookup.Good` requires the supplied counts to be
the ideal ones on all reachable predicted extents.
There is no obligation on unused calls. `reference`
equates this entire procedure with direct mixed
unranking, including rejection. The default provider
recomputes a window starting at zero. The result
and byte-level inverse proofs can therefore be reused
when replacing it by a verified table or a hybrid
lookup. The prototype uses naturals for offsets and
the local subtraction, with bit-vector windows.

## Work counts

[TLookupStudy](../TLookupStudy.lean) tests 1,658 successful codes across all
extents through 103 and three unused endpoints.
The exhaustive search would discard 80,066 longer
intervals. The predictor is queried 1,654 times,
and 631 decisions require a final shift. But the
default seed construction makes 90,071 forward
steps. These operations have different meanings
and costs. Eliminating the interval scan does not
alone prove a net improvement. It makes window
initialization an explicit target for a storage
versus reconstruction study.

Replay [TLookup](Data/TLookup.csv) with `lake exe TLookupStudy | cmp - Research/Data/TLookup.csv`.
