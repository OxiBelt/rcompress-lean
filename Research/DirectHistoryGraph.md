# Restricting the source graph before match search

## Clip before comparing bytes

Let H be the allowed history and W the original window. Set
W′=min(W,H) and retain at most min(depth,W′) candidate positions
in each hash chain. The chain consists of earlier positions in
strictly decreasing order. If i−j ≤ W′, fewer than W′ distinct
earlier positions can be closer than j. This stays true with
hash collisions. Such a retained copy cannot be lost by the
additional visit cap. A rejected original distance cannot be
rescued under H by independent period skipping.

[HistoryGraph](../RCompress/Algorithms/Waves/HistoryGraph.lean) proves the exact relation for each edge and route.
`charges` identifies the entire attainable price set by using
the first lane's mandatory distance. `equivalent` specializes
it to the executable parser. `horizon` compares ring allocation
limits. For minimum length at least three, even an unrestricted
comparison only needs depth covering W′. This uses the existing
three-byte index theorem and retains the original limits in
the final source statement.

## Controls and costs

[PHistoryStudy](../PHistoryStudy.lean) compares six sources, four depths and nine history caps
using an intentionally collision-prone seven-slot index.
The 216 controls reduce candidate lookups from 78,282 to 37,292
and expanded edges from 337,860 to 117,538. The two sets of
[horizons](DirectGraphHorizon.md) sum to 2,088 and 1,328 slots.
The 320 selected solutions on the reduced side all replay.
Small sources additionally compare the full filtered route lists.
Reproduce [PHistory](Data/PHistory.csv) with `lake exe PHistoryStudy | cmp - Research/Data/PHistory.csv`. Input indexing is common work and
the totals count each workload separately. A large cap may
leave the graph unchanged.
