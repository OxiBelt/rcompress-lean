# Reuse frontier scans in a complete joint parse

[SkylineCachedSolver](../RCompress/Formats/Deflate/Learned/SkylineCachedSolver.lean) substitutes the cached activation loop into the verified
selector. Its output edge function agrees with the eager list
including order. Hence the ring and final answers agree without
another tie argument. The fallback retains the general guarded
selection method on narrow history budgets.

[JSkyCachedStudy](../JSkyCachedStudy.lean) replays every selected block under the original history.
The experiment checks the cached tree against both eager methods
and records witness or order changes relative to the late-price
baseline. Reproduce [JSkyCached](Data/JSkyCached.csv) with `lake exe JSkyCachedStudy | cmp - Research/Data/JSkyCached.csv`. That last comparison is
a distinct contract from eager versus cached identity.

A port must retain the tariff and cap used to construct each
cached frontier, or start a new cache if either changes. The
model creates a cache per position and book. Cross-position
validity is a separate question.
