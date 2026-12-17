# A route comparison can ignore block payloads

[RenamedCost](../RCompress/Formats/Zstd/Catalogue/Relabel/RenamedCost.lean) cancels unchanged blocks, trailers, skips and all header fields except the selector. The same identity works with nonminimal source fields because both alternatives replace them. The destinations may use different compatible policies. The equivalence is conditional on both routes actually being admitted.

[NIMinStudy](../Experiments/NIMinStudy.lean) independently emits all 24 permutations of four receiver slots across five request-frequency profiles. [NIMin](Data/NIMin.csv) records the number of tied optima. Original headers have four-byte selectors even for small IDs. Compare the alternative outputs directly to distinguish assignment savings from canonicalization of the original. The objective excludes dictionary distribution costs. Reproduce with `lake exe RelabelSeriesStudy NIMin | cmp - Research/Data/NIMin.csv`.
