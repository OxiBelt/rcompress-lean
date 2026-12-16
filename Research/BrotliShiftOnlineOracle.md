# Prove the scanner returns every alias in order

[ProgressionBridge](../RCompress/Formats/Brotli/Scalars/ProgressionBridge.lean) maps each live row directly to start, step and count. Uniqueness of the mask and exact membership identify the same progression obtained from the pivot. Reject corresponds to no progression.

The two algorithms reach identical answers by different routes. A batch search can reuse normalized keys. A one-pass pair comparison can intersect local conditions, with no normalization or trial field replay. The exhaustive decoder still provides an independent test oracle. [LTLinkStudy](../LTLinkStudy.lean) ran 5,242,880 parameter attempts for [LTLink](Data/LTLink.csv). Reproduce with `lake exe LTLinkStudy | cmp - Research/Data/LTLink.csv`.
