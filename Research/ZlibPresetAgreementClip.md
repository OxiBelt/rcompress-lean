# Stopping a comparison at the current threshold

[CachedAgreement](../RCompress/Formats/Zlib/Preset/CachedAgreement.lean) uses the common-prefix identity at any smaller cap. Clipping the prefix length to the active cutoff commutes with taking the minimum of two tiers. This means an earlier mismatch bounds the work of later comparisons. If only identifier equality still matters, no historic bytes need inspection.

The experiment uses constructed equal-ID histories with a known first difference. It charges one paired position per observed equal byte and the first differing position if reached, capped by available work. The model excludes creating the images and the initial checksums. An early mismatch can make the difference large, while a full-window-compatible set may see no saving.

[NBChunkStudy](../Experiments/NBChunkStudy.lean) records both capped and uncapped comparisons at all eleven prior codes. See [NBChunk](Data/NBChunk.csv). Reproduce with `lake exe PresetGroupStudy NBChunk | cmp - Research/Data/NBChunk.csv`.
