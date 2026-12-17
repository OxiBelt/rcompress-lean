# Sharp bit budgets for quartets

[UniqueCardinalities](../RCompress/Formats/Brotli/Segmentation/UniqueCardinalities.lean) permits any encoder of a quartet into a fixed-width field and any decoder. Every attainable observation must have an index. Conversely an index into the distinct image recovers each observation. For an interface answering only a chosen operation and counter, query every legal arrival to reconstruct the full observation, then apply the same counting argument.

Consequently a full report cannot fit in nine bits even with unlimited decoding tables. Ten bits allow 1,024 values, so the original 625-code index is already width-optimal for the complete report. This bound does not constrain variable-length coding, reports conditioned on a known arrival, or decoding with the original quartet as additional information.

[MFLowerStudy](../Experiments/MFLowerStudy.lean) records direct rank round trips and the rejected truncations in [MFLower](Data/MFLower.csv). Use separate fields when only one projection is hot. The optimal bit count by itself makes no prediction about loads or instruction latency. Reproduce with `lake exe BrotliTilesStudy MFLower | cmp - Research/Data/MFLower.csv`.
