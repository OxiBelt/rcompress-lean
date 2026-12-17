# A separating token at every legal distance

[ProbeWire](../RCompress/Formats/Zlib/Preset/ProbeWire.lean) spells a match of length three at distance i+1. A hypothetical history of that length is used solely to establish fixed-code readiness. The parse is independent of actual history. The independent token spelling then reduces every interpretation of those specific bytes to the one copy step on the actual history.

The fixed header and end marker cost ten bits together. The match length needs seven bits and the distance symbol five, followed by the distance extras. Round the complete bit count to bytes. No dictionary selection has been performed at this layer.

[NAFixedStudy](../Experiments/NAFixedStudy.lean) checks the full distance range using the token parser. Boundary cases also exercise both rule choices, sufficient and insufficient output credit and a one-byte suffix. [NAFixed](Data/NAFixed.csv) assigns each distance to the first zlib window that admits it. Reproduce with `lake exe PresetReachStudy NAFixed | cmp - Research/Data/NAFixed.csv`.
