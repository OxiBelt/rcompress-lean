# The exact packed footprint

[MarkFootprint](../RCompress/Algorithms/Reservation/MarkFootprint.lean) bounds a bill through target v by L = min(allowed writes at v, v(v+1)/2). Success uses F(v) as the highest price. On failure at f the previous optimum F(f−1) is the highest. In either case the final footprint is at most floor(L/64)+1 words. The extra bit for zero matters even when the price is an exact multiple of 64.

[NPMemoryStudy](../Experiments/NPMemoryStudy.lean) records payload bytes and padding in [NPMemory](Data/NPMemory.csv). Under factors 3, 4, 4 at 32,768 slots the 59,524 bill occupies 931 words or 7,448 bytes. Under forced unit growth at 2,048 slots the 2,098,176 bill occupies 262,280 bytes. This counts logical word payload alone. Reserve space for scalar state, returned events, allocator rounding and any overlapping buffers separately. Reproduce with `lake exe GrowthRanksStudy NPMemory | cmp - Research/Data/NPMemory.csv`.
