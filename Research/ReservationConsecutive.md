# The successor price pays for its search

[PriceGap](../RCompress/Algorithms/Reservation/PriceGap.lean) begins at F(i)+1 with the final known price as inclusive limit. By [the image relation](ReservationPriceSet.md) the first success is F(i+1). This costs exactly F(i+1)−F(i) probes. Starting with a meter equal to the present price leaves the meter equal to the next price. At the final marker the scan range has length zero.

[NPRangeStudy](../Experiments/NPRangeStudy.lean) checks each hop and the last sentinel in [NPRange](Data/NPRange.csv). At 32,768 slots the 2, 3, 4 profile has maximum single gap 15. The 3, 4, 4 profile has a gap of 144. A good aggregate bound does not eliminate a long individual scan. Reproduce with `lake exe GrowthMarksStudy NPRange | cmp - Research/Data/NPRange.csv`.
