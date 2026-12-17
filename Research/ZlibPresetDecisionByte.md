# Two preset decisions in one byte

[DecisionNibbles](../RCompress/Formats/Zlib/Preset/DecisionNibbles.lean) assigns two slots to each stored byte. A decoder for externalized records checks both nibbles are below eleven before forming the finite labels. The cost of an odd final entry is one byte. Keep a separate length so the padding entry cannot be queried. The paired function only specifies complete bytes.

Direct extraction needs a shift and mask or their division and remainder equivalents. This gives a baseline for comparing a denser representation. These are private research records and do not change zlib fields.

[NBPackStudy](../Experiments/NBPackStudy.lean) enumerates every byte, round-trips every admitted pair and checks both positions against all eleven query thresholds in [NBPack](Data/NBPack.csv). Reproduce with `lake exe PresetRadixStudy NBPack | cmp - Research/Data/NBPack.csv`.
