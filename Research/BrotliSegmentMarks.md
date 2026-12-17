# Carry boundary flags across arbitrary byte cuts

[UnitStarts](../RCompress/Formats/Brotli/Segmentation/UnitStarts.lean) emits a mark when the incoming counter is zero, then applies the current octet's countdown transition. For a legal unit, no later byte in its extent can be marked. Its outgoing count is the requested width less the amount actually present.

Passing the countdown suffices for segmentation. A full streaming rewrite may still need retained payload octets until the final unit is known complete. Finalizing the bytes at each packet boundary would lose this information.

[MDFlagsStudy](../Experiments/MDFlagsStudy.lean) records the checks in [MDFlags](Data/MDFlags.csv). Reproduce with `lake exe BrotliLanesStudy MDFlags | cmp - Research/Data/MDFlags.csv`.
