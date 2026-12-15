# Constant-time joins of priced token regions

## Meet at a token boundary

For an already priced left path store its terminal [carry](DirectTokenJump.md)
(A,o). For the right path store its [backward summary](DirectReverseTokens.md)
(P,R). The price of their concatenation at the same width and
history cap is A+P−[o≤R]. `seam` proves this under valid
consecutive expansion. `tight` shows that a boundary charged
independently costs zero or one extra issue. An empty left
path starts at closed occupancy w and cannot spuriously save
a charge.

To evaluate a candidate interior parse, advance its tokens
from the saved left carry and then join the result to the
unchanged right summary. `probes` in [ReversePackets](../RCompress/Algorithms/Waves/ReversePackets.lean) gives the exact
identity. If the new fragment has the same decoded bytes, a
previously valid later suffix still has its required prefix.
Entropy state, cache history and format constraints can still
differ. Preserve those separately. Evaluate original tokens
before attempting to splice the actual task sequences.
The identity prices a reoptimized schedule.

## Evidence and limits

[DSeamStudy](../DSeamStudy.lean) checks every cut and interior subpath on five parses
at eleven widths and three controls. There are 345 positive
savings at 1,617 cuts. All 15,774 subpaths agree. Given their
summaries, the subpaths would use 112,332 token steps in total
against 336,996 for repricing whole paths. The experiment
recomputes the reference summaries. The two step counts
exclude their preparation, storage and lookup. Reproduce
[DSeam](Data/DSeam.csv) with `lake exe DSeamStudy | cmp - Research/Data/DSeam.csv`.
