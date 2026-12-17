# Comparing complete files to packetized preset replays

[CataloguePackets](../RCompress/Formats/Zlib/Preset/CataloguePackets.lean) calls the incremental zlib reader once per attempted choice on a reusable packet sequence. Its packet theorem identifies the complete result, including output limit and exact end. Replacing the candidate function pointwise preserves the reduction. Flattening the same stream under any other partition gives the same classification.

This is an executable replay baseline. It requires access to packets for each candidate. It does not establish that a one-pass receiver can replay arbitrary prefixes without retaining them. The complete-file fast path can use a known length. Without one, use the full history guarantee or defer the bounded decision.

[NCSplitStudy](../Experiments/NCSplitStudy.lean) covers every two-part split with a zero-length packet inserted, including trailing input and partial fields. [NCSplit](Data/NCSplit.csv) counts those splits separately from the single-byte controls. Reproduce with `lake exe CatalogueDecisionStudy NCSplit | cmp - Research/Data/NCSplit.csv`.
