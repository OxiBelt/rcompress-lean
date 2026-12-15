# A directory for independent rank runs

The [triangular tag](ContainerRestartTags.md)
allows the reader to separate address discovery
from rank decoding. A plan is an ordered list of
nonempty chains. Each chain independently satisfies
the reverse grouping rule and contains at most D
blocks. The receiver knows the cap, D and the
number of chains.

[TileRestart](../RCompress/Formats/Container/TileRestart.lean) serializes the fixed-width directory first,
then emits chain bodies in plan order. Within
each body the last block comes first. Read a tag,
recover the block count and derive its expected
length. After reading a body, recompute the tag
and require equality. The whole parser accepts
precisely the legal plans with the specified count
and exact suffix. It allows a fresh grouping
decision at each restart.

## Random access and cost

Sum the advertised bit lengths of preceding runs
to find the requested start. Take only the proposed
span and require both exact consumption and matching
tags. `access` proves this returns the corresponding
run of every valid plan, including when other bits
follow the last body. An implementation can scan
the directory once or build a parallel prefix sum
to compute all offsets. This does not validate an
unread payload. Preserve bounds and the final
full validation wherever the caller requires it.

The total theorem charges every directory field
as well as every body bit. The external parameters,
byte alignment, temporary buffers and cost of
index construction remain outside this size model.
The depth limit concerns dependencies inside each
rank run. It does not include reading the directory.

## Evidence

[TRestartStudy](../TRestartStudy.lean) tests 56 cap and depth combinations. In
total 616 blocks occupy 192 runs, with 856 tag
bits and 16,414 payload bits. The test queries
runs in reverse order. It also checks final-bit
truncation and mutates 1,013 separate bit positions.
Of the changed inputs 414 reject and 599 still
parse, in which case the reconstructed bits and
remaining suffix must reproduce the exact mutation.
A directory match alone is not an integrity check.

Replay [TRestart](Data/TRestart.csv) with `lake exe TRestartStudy | cmp - Research/Data/TRestart.csv`.
