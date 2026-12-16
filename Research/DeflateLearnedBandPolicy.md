# Fan out decisions from distinct fees to physical edges

Use one Boolean for each unique price key and one for shared
occupancy. Query the chosen tree and distribute each result to
the indices of the original tokens. [LearnedBandPolicy](../RCompress/Formats/Deflate/Learned/LearnedBandPolicy.lean) proves that a false
flag can only hide an empty suffix or a zero charge. The remaining
physical edge still passes through the individual fit and issue
logic. This preserves both order and transfer choices.

[JBandPolicyStudy](../JBandPolicyStudy.lean) uses a first-hit scan on unique keys in groups of a fixed
length. It alternates synthetic empty and singleton lookups, then
compares the entire output with direct edge offers. Reproduce
[JBandPolicy](Data/JBandPolicy.csv) with `lake exe JBandPolicyStudy | cmp - Research/Data/JBandPolicy.csv`. The probe count represents the tree trace,
excluding grouping, index search, price-table preparation and
evaluation of the returned vector in the Lean model.

For an independent port, capture the result once, cache prices
lazily or reuse previously built tables, and retain original
distances for scheduling. The at-most-thirty key bound is too
large for unconditional subset enumeration. Use the proved
low-state strategy or reserve offline synthesis for small groups.
