# Exact byte tiers for fixed distance probes

[ProbeThreshold](../RCompress/Formats/Zlib/Preset/ProbeThreshold.lean) applies the proved monotonicity of fixed distance prices. Only the transitions at positions 15, 16, 4,095 and 4,096 require numerical evaluation. These are zero-based positions. The corresponding last short distances are 16 and 4,096. Both tiers use the whole-byte budget after end padding.

This stage establishes attainability. Looking only at the cost of one proposed encoding cannot establish a lower bound over other encodings. In particular a dynamic alphabet could make the token itself shorter while paying more for its declaration.

[NARadiusStudy](../Experiments/NARadiusStudy.lean) materializes every fixed distance probe once and tests all prefixes of the admissible distance ranges against the predicted count. [NARadius](Data/NARadius.csv) records both sides of each boundary, with zero for a missing neighbor. Reproduce with `lake exe PresetReachStudy NARadius | cmp - Research/Data/NARadius.csv`.
