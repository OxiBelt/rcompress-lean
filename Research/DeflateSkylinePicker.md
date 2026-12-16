# Prove support and replacement coverage for every edge

For literals use the filtered input edge itself. For a copy,
retrieve its active span, recover its length and distance
availability and choose a representative from the
[complete distance frontier](DeflateSkylineFrontier.md).
The shared length charge cancels and the
[physical comparison](DeflateLearnedReplace.md) supplies the
joint replacement relation. The proof in [SkylinePicker](../RCompress/Formats/Deflate/Learned/SkylinePicker.lean) requires
positive width and the history condition explicitly.

[JSkyPickStudy](../JSkyPickStudy.lean) reuses the preset workload of the
[graph experiment](DeflateSkylineGraph.md) but tests each omitted
edge with the original general simulation predicate. Reproduce
[JSkyPick](Data/JSkyPick.csv) with `lake exe JSkyPickStudy | cmp - Research/Data/JSkyPick.csv`. The numerical reduction in edges precedes
suffix extension. It does not include the cost of building the
table, the number of resulting proposals or tie changes.
