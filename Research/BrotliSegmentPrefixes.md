# Boundary flags from exclusive counter prefixes

[CarryScan](../RCompress/Formats/Brotli/Segmentation/CarryScan.lean) records each state before its byte transition. This exclusive convention is important because the final output state of the word is unnecessary for locating internal leaders. For a chunk embedded in a larger input the last transition may still be needed to summarize its effect.

The intermediate tables are mathematical transfer functions. Their construction is bounded for each byte and independent of the surrounding bytes. The prefix stage is where serial dependencies would otherwise accumulate.

[MDPassStudy](../Experiments/MDPassStudy.lean) records the checks in [MDPass](Data/MDPass.csv). Reproduce with `lake exe BrotliLanesStudy MDPass | cmp - Research/Data/MDPass.csv`.
