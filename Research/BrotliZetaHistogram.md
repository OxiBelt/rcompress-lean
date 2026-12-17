# Exact scatter into fixed counter arrays

[RequiredMasks](../RCompress/Formats/Brotli/Snapshots/Order/RequiredMasks.lean) abstracts just the counter encoding and decoding operations. Each input increments one position by array modification. For a tracked key m holding q, the invariant after scattering the suffix is q plus its count of m. The side condition q plus the suffix length at most the counter limit is sufficient even if the suffix contains nothing but m.

Initialization costs 2^n cleared positions, followed by one index operation per page. The retained table has exactly 2^n positions. These are logical counts. Array copying, the size of natural numbers and allocator costs require separate treatment. In-range ordinals give in-range masks. The low-level scatter ignores out-of-range writes, so its contract only specifies the keys inside the array. Input validity must come from the ordinal layer.

[MOHistStudy](../Experiments/MOHistStudy.lean) compares each position to a list count, including samples containing the first invalid key. [MOHist](Data/MOHist.csv) gives occupancies and represented totals. Reproduce with `lake exe ZetaLayersStudy MOHist | cmp - Research/Data/MOHist.csv`.
