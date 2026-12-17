# Enumerate every admitted singleton wire

[AllStaticOracle](../RCompress/Formats/Shared/Search/AllStaticOracle.lean) enumerates all 28 base lengths, all original IDs at each length and every matching static word using the ordinary lookup interpreter. For each occurrence it scans both profiles, every configuration and every nominal symbol via the affine extra-field oracle. It then packs the actual payload for each of the 15 ordinary or 53 extended window values as appropriate.

The oracle does not use the class index, smaller-side policy or optimal price function. It intentionally shares the verified bit writer for membership in the stated wire language. Its memory and work grow with the full list of possible addresses and spellings. Keep the executable oracle to small examples. [LXBruteStudy](../Experiments/LXBruteStudy.lean) checks membership as well as length in [LXBrute](Data/LXBrute.csv). Reproduce with `lake exe BrotliLengthsStudy LXBrute | cmp - Research/Data/LXBrute.csv`.
