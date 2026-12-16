# Distinguish masks even when minima coincide

[MaskIdentity](../RCompress/Formats/Brotli/Scalars/MaskIdentity.lean) separates different minima using membership, then uses the gap between the allowed powers of two when the minima coincide. The separating value fits the 16-bit domain because the smaller step is at most half the larger one.

Caching only a minimum discards information needed by subsequent intersections. The family fixing the low seven bits to zero accepts 128. The singleton zero does not. This distinction survives even when only a later existence decision matters.

[LTUniqueStudy](../LTUniqueStudy.lean) records the checks in [LTUnique](Data/LTUnique.csv). Reproduce with `lake exe LTUniqueStudy | cmp - Research/Data/LTUnique.csv`.
