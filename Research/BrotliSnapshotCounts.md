# A resumable histogram of future hits

[SnapshotHistogram](../RCompress/Formats/Brotli/Segmentation/SnapshotHistogram.lean) allocates K natural counters for candidate increases from zero to K. For a legal request increment its within-row index when it lies in the array. All indices at least K remain misses for every considered cap. Retain the overall trace length separately. The array is a summary for setting a cap, independent of the rewrite parameter and source bytes.

The fold takes one legality check per request and at most one logical counter update. It composes over arbitrary packetizations. The abstract storage bound is K counters, whose values may reach the trace length. A fixed-width port needs an explicit count bound or a wider counter. Preserve exclusive array ownership to realize in-place updates. The proof counts logical operations and does not assume Lean always reuses storage.

[MGCountStudy](../Experiments/MGCountStudy.lean) splits the input after one third and compares the resumed array to a single fold. In [MGCount](Data/MGCount.csv) the largest cases sample individual bins every 251 positions and still check the entire array total. Reproduce with `lake exe BrotliCapStudy MGCount | cmp - Research/Data/MGCount.csv`.
