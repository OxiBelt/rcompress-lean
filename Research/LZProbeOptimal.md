# Find the best aggregate price at the minimax peak

Two-sided coverage plus separation yields exact efficient
membership. If a retained offer were strictly dominated, covering
the challenger would give a second comparable retained offer.
Conversely a covering offer for an efficient point must have the
same score. [ProbeOptimal](../RCompress/Algorithms/Waves/ProbeOptimal.lean) also applies the
[universal regret theorem](LZProbeMinimax.md) and cube completeness
to rule out any peak below the known minimum on the full cube.

[JAdaptiveStudy](../JAdaptiveStudy.lean) checks the unique efficient score at the minimax peak and
compares its sum with that of the direct selector. At three edges
with H = 9 and A = 1, the selector has total regret 21. The
best minimax tree has total 11. Reproduce [JAdaptive](Data/JAdaptive.csv) with `lake exe JAdaptiveStudy | cmp - Research/Data/JAdaptive.csv`.

This improvement leaves the minimax theorem intact. Its objective
does not select among peak ties. The result suggests examining the
order of individual fee queries before increasing search depth.
