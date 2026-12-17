# Two telescoping resource equations

[SliceCharge](../RCompress/Algorithms/Reservation/SliceCharge.lean) gives each fragment a charge of one masked count. A new word load is necessary only at an aligned starting boundary. After consuming a fragment from high to low, the loaded count plus floor(low/64) equals the earlier loaded count plus floor(high/64). Across a whole nonempty interval its number of intersected words is the difference of the two floor terms plus one if high is unaligned.

[NRChargeStudy](../Experiments/NRChargeStudy.lean) checks load changes and disjoint interval sums in [NRCharge](Data/NRCharge.csv). For every span, 252 of 256 test endpoints are unaligned and the initial fragment can reuse their preloaded word. All preloads must be charged when resetting between unrelated queries. Reproduce with `lake exe GrowthWordsStudy NRCharge | cmp - Research/Data/NRCharge.csv`.
