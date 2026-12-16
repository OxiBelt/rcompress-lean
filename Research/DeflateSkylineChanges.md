# Detect exact invalidation at the written slot

[SkylineUpdates](../RCompress/Formats/Deflate/Learned/SkylineUpdates.lean) uses the single-cell write law for the learned table.
The size never changes. A rejected offer has no effect and any
possible difference for an admitted offer is confined to its
address. Comparing just that cell therefore determines whether
the represented array is still identical.

[JSkyUpdatesStudy](../JSkyUpdatesStudy.lean) cross-checks each local observation against whole-array
equality on three books and ten widths, including rejected and
repeated distances. Reproduce [JSkyUpdates](Data/JSkyUpdates.csv) with `lake exe JSkyUpdatesStudy | cmp - Research/Data/JSkyUpdates.csv`. The repeated
input result is an executable observation on these sets.

A port should capture the prior slot before an in-place write
and invalidate on any change of representative. Comparing only
its numerical price would miss equal-price distance updates that
affect later schedule simulation.
