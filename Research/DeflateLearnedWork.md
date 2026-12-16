# Separate support checks from suffix visits

[LearnedWork](../RCompress/Formats/Deflate/Learned/LearnedWork.lean) exposes two solvers for a fixed book. Use `guarded` for
deterministic reference witnesses and `sparse` if equal-price
representatives may change. Both accept preset history. The cost
inequality concerns the ordered variant. First discard disabled
edges, then use the subsequence property of every reached suffix.
Combine that bound with the two
[proposal bounds](DeflateLearnedThreshold.md).

[JBridgeStudy](../JBridgeStudy.lean) crosses four sixteen-byte inputs, five books and four depths.
The first visit count uses the original suffix table. The second
uses the early table while still looking up all fitting edges. The
third also rejects unsupported edges before the lookup. The probes
column charges one eligibility test per fitting edge. The gates column
counts successes. The prices column counts useful frontier outputs.
Reproduce [JBridge](Data/JBridge.csv) with `lake exe JBridgeStudy | cmp - Research/Data/JBridge.csv`.

On sixteen zeros at depth sixteen, book two reduces 1,142 visits to
97 at a cost of 890 checks. Book four keeps all 1,251 visits for
the same 890 checks. The empty book saves all visits but supplies
no solution. A hardware implementation should first examine the
alphabet, choose a path per workload, and keep a fallback for
unrepresentable input. Aggregate counts alone cannot determine a
winner. Copy matching, allocation and cache misses are unpriced.
