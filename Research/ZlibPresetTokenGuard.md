# A preset-independent feasibility gate

[TokenEnvelope](../RCompress/Formats/Zlib/Preset/TokenEnvelope.lean) checks copy lengths and positive distances, the maximum reach and total token size. When these pass, a zero-filled history of the minimum required length witnesses structural feasibility. No actual dictionary has yet been selected. A trailer can still fail. This gate is a work control independent of later semantic checks.

The initial experiment rebuilt a ring per test using the minimum available history and became expensive at 32,768 slots. Because feasibility depends on sufficient length, the final reference reuses one initialized full history per window. Both runs produced SHA-256 `38c303c8eacec25529d24f1551dd4ad3bb60d216999ecc87d20fecaceb5232c9`. This is a harness optimization. It does not establish a native performance result.

[NDReadyStudy](../Experiments/NDReadyStudy.lean) includes malformed lengths, zero and out-of-window distances and small output limits. [NDReady](Data/NDReady.csv) records the largest projection among feasible traces. Reproduce with `lake exe ProjectResultStudy NDReady | cmp - Research/Data/NDReady.csv`.
