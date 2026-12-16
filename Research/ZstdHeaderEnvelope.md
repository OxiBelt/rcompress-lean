# A smaller joint header allowance

## One block, two header counts

Suppose a competitor beats plain storage and our bit count
is no greater. The [source constraint](ZstdModelGap.md)
gives L+7 ≤ n for our literal pool. Both counts also satisfy
L+3C ≤ n. The possible loss is at most the literal header
plus the sequence count header less two. Combining these
constraints tightens the previous separate maxima.

| Source length | Maximum additive loss allowed | First feasible count pair in the relaxation |
| --- | ---: | --- |
| 0–38 | 0 | (2,1) from length nine |
| 39–415 | 1 | (32,1) |
| 416–4,479 | 2 | (32,128) |
| 4,480–101,631 | 3 | (4096,128) |
| 101,632–131,072 | 4 | (4096,32512) |

[HeaderEnvelope](../RCompress/Formats/Zstd/Joint/HeaderEnvelope.lean) proves the inequality for arbitrary legal paths,
including the trivial case when the competitor cannot
beat plain storage. It also proves the upper envelope
is attained under the count inequalities for n ≥ 9.
These arithmetic witnesses do not establish that each
loss is attainable by a real bit-optimal parse.

## Check every nontrivial length

[ZTiersStudy](../ZTiersStudy.lean) evaluates all nine threshold count pairs at every
length nine through 131,072. There are 4,519 strict bound
improvements over the [independent estimate](ZstdExact.md).
The largest newly covered interval is 97,536 through
101,631. Reproduce [ZTiers](Data/ZTiers.csv) with `lake exe ZTiersStudy | cmp - Research/Data/ZTiers.csv`. The comparison is
valid under the same explicit-offset and predefined-table
assumptions as the section price proof.
