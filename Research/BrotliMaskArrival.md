# Recovering the effective incoming counters

[FirstFlags](../RCompress/Formats/Brotli/Snapshots/FirstFlags.lean) observes one Shift and one Ferment start mask on the same bytes. When a counter is pending the worker emits false and decrements it. With counter zero it emits true before it sees the current byte. Counting leading false flags therefore recovers the pending counter, except that the end of the input can cut the countdown short.

Clip both coordinates by the number of remaining bytes. For a fixed input this preserves the observation and identifies precisely the indistinguishable arrivals. Across different inputs the two observed prefix lengths still recover the same clipped state. This enables a disjoint partition of the language of masks by successor.

[MIHeadStudy](../Experiments/MIHeadStudy.lean) checks 42 possible incoming pairs on 128 words per length in [MIHead](Data/MIHead.csv). Only twelve states are needed by the original two rewrite rules. Extra inputs exercise the clipping lemma. Reproduce with `lake exe MaskLanguageStudy MIHead | cmp - Research/Data/MIHead.csv`.
