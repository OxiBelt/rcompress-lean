# Linear consensus for a set of known presets

[GroupAgreement](../RCompress/Formats/Zlib/Preset/GroupAgreement.lean) defines consensus by quantifying over both members independently. If each member agrees with one anchor, the chain inequality gives the condition on every pair. For a merge the bridge between the anchors is sufficient to transport both within-group guarantees.

With N positive members, the reference scan uses N−1 pair evaluations. The independent oracle can avoid symmetric duplicates but still uses N(N−1)/2. Per-pair checksum and history work differ with length. The comparison-count reduction alone gives no bound on native speed.

[NBScanStudy](../Experiments/NBScanStudy.lean) tests repetitions and different cutoffs through 32 members. [NBScan](Data/NBScan.csv) records the count of compatible full-window queries. Reproduce with `lake exe PresetGroupStudy NBScan | cmp - Research/Data/NBScan.csv`.
