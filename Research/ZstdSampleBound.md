# Bound the extra filtering work

## What the factor count omits

The [projected implementation](ZstdFeasibleMaximum.md)
can test the same 73 delayed positions for each of five
literal candidates. It also tests up to three match counts
per literal candidate. [SampleBound](../RCompress/Formats/Zstd/Joint/SampleBound.lean) proves the resulting sum
is at most 380 tests and bounds the number of retained
entries. The sum of that eligibility count and the 81
factor samples is at most 461. This arithmetic count
assigns no hardware weights to either operation.

A table baseline might instead visit all 1,095 triples.
With small filtered sets, direct testing can be competitive.
The estimates exclude terminal checks, branch outcomes,
comparisons within maximum selection and cost of constructing
a single price. Total retained entries over one call are
not a simultaneous allocation bound.

## Controls

[ZSampleCostStudy](../ZSampleCostStudy.lean) gives the second ledger 64 additional committed bits
to reach the table path. The eight shapes, all 64 ordered
pairs and ten horizons include status combinations suitable
for the local work bound without asserting source reachability.
At the largest horizon the three measured peaks are 63
factors, 290 eligibility tests and 825 Cartesian slots.
Reproduce [ZSampleCost](Data/ZSampleCost.csv) with `lake exe ZSampleCostStudy | cmp - Research/Data/ZSampleCost.csv`.
