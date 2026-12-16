# Streaming a sequence of capped commitments

[SequentialRisk](../RCompress/Formats/Zstd/Templates/Schedule/Robust/SequentialRisk.lean) passes the actual outgoing origin to the next packet. A global witness exists by translating and joining the logs, but packet emission uses only local counts. The return value carries block bytes, terminal state, sum of prices and sum of risks.

A port can write the body incrementally and maintain two checked counters. Once the batch is emitted and its final state saved, the earlier logs can be released. The full list returned by Lean is an executable transcript for comparison.

[KRMultiStudy](../KRMultiStudy.lean) checks transitions, accumulated charges, terminal origin and exact decoding in [KRMulti](Data/KRMulti.csv). Reproduce with `lake exe KRMultiStudy | cmp - Research/Data/KRMulti.csv`.
