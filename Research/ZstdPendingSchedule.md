# Test the decoder continuation before delayed prices

## Same pruning, cheaper questions first

A decoder continuation compares issue count and available
room. If it fails, comparing the delayed Zstandard prices
cannot change this decision. [PendingSearch](../RCompress/Formats/Zstd/Joint/PendingSearch.lean) supplies the reordered
procedure to the actual [circular parser](ZstdPendingSearch.md),
with the [bounded policy](ZstdPendingEffort.md) for the
remaining calls. The logical order stays the same. Equality
of the chosen witnesses is stronger than agreement on the
set of attainable prices alone.

The [ordered trace](WavePreferenceTrace.md) now prices each
row. Its probe count is at most both the direct scan total
and 73 times the number of order tests. This remains true
at every cutoff. The cost includes two resolutions per price
probe. Explicit construction of lists, the separate index
pass, order comparisons and graph generation are excluded.

## Small search workloads

[ZFastStudy](../ZFastStudy.lean) records six sources and two widths, with 17 buckets,
depth three and allowance 16. It validates every pruned row,
compares complete solver outputs and decodes all 22 solutions.
The diagnostic table retains all rows. The live solver can
still use its bounded history of rows.

Across 11,240 proposals, 19,094 ordered comparisons consume
305,657 direct probes. A guarded policy with cutoff 24 takes
93,889. Checking decoder room first eliminates 4,034 coding
comparisons and the same cutoff now takes 81,678 probes with
2,133 merges. Cutoffs zero and 73 give 80,129 and 105,400
probes. The counts expose a tradeoff. An extra merge to save
a single comparison may cost more than the comparison itself.
Reproduce [ZFast](Data/ZFast.csv) with `lake exe ZFastStudy | cmp - Research/Data/ZFast.csv` and retain each workload separately.
