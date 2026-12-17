# A factorial oracle over emitted fields

[ShortOracle](../RCompress/Formats/Brotli/Snapshots/Order/ShortOracle.lean) builds both field arrays for each candidate order. The oracle uses neither prefix utilities nor the two-coordinate formula. Completeness follows from the independent permutation enumerator. Cost equality is proved by applying each minimizer to the other, so it does not require the same winning order.

On the five-symbol, 129-position case with four full 32-position pages followed by one entry, the original total-width strategy used 35 bytes and the best attainable cost was 24. The new solver returns that cost with a single call. This outcome uses the improved tie criterion and is separate from the strict three-call witness.

[MPCheckStudy](../Experiments/MPCheckStudy.lean) replays aligned and incomplete cases through six symbols. [MPCheck](Data/MPCheck.csv) keeps the earlier costs and the new emitted minimum side by side. Exhaustive construction scales factorially and is only a reference. Reproduce with `lake exe TailSearchStudy MPCheck | cmp - Research/Data/MPCheck.csv`.
