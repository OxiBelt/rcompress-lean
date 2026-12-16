# When an extended static distance is compulsory

[EarliestFloor](../RCompress/Formats/Brotli/Reference/EarliestFloor.lean) introduces Required by universally quantifying over other IDs for the same length and output. It allows several hits at wide addresses. If the first matching ID is already beyond the ordinary limit, all later hits are too. The preceding alias theorem proves the new lower bound by contradiction.

This criterion concerns the first static copy. A compressor allowed to use another base length, literals, several commands or a different stream layout is outside that comparison. The example will also rule out other base lengths for its particular word.

[LVFirstStudy](../LVFirstStudy.lean) records the checks in [LVFirst](Data/LVFirst.csv). Reproduce with `lake exe LVFirstStudy | cmp - Research/Data/LVFirst.csv`.
