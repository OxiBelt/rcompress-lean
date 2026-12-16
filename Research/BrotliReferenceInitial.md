# Use the initial distance cache through sixteen

[ShortIndices](../RCompress/Formats/Brotli/Reference/ShortIndices.lean) picks explicit short symbols for the prescribed initial recent-distance state. A second configuration uses the numeric inverse in the direct region. Counts in [LUCache](Data/LUCache.csv) from [LUCacheStudy](../LUCacheStudy.lean) include different configurations and all cache and direct aliases. The lower bound at seven comes from the general reach theorem, which also includes symbols with extra bits.

Do not reuse the cache shortcut after unrelated commands have changed recent distances. The modeled singleton pays for an explicit distance alphabet even when selecting a short symbol. Reproduce with `lake exe LUCacheStudy | cmp - Research/Data/LUCache.csv`.
