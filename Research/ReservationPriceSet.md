# One bit per possible price

[PriceSet](../RCompress/Algorithms/Reservation/PriceSet.lean) defines the relation to the mathematical reference table independently of how the bitset is built. A set bit at n requires an actual row with price n, and every row's price must be set. Appending row y after j adds exactly the mark at y+F(j). Strict price ordering makes the intervening gap empty. Mark zero must be present even when no positive target is reachable.

[NPFaithStudy](../Experiments/NPFaithStudy.lean) checks preservation of all earlier marks at each successful extension and scans the final bitset against the full table in [NPFaith](Data/NPFaith.csv). The table occurs in the refinement and the test harness. The packed planner does not retain it. Reproduce with `lake exe GrowthMarksStudy NPFaith | cmp - Research/Data/NPFaith.csv`.
