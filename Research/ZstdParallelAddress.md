# Mixed-radix parallel region probes

## One mixed-radix digit per round

With current base b, remaining capacity s and w lanes,
compare thresholds b+s through b+ws in parallel. Their
success count is the smaller of w and floor((g−b)/s) for
the target region g. Advance the base by s times this count.
The residual uncertainty is strictly below s. The empty
schedule has capacity one.

[ParallelAddress](../RCompress/Formats/Zstd/Joint/ParallelAddress.lean) proves the interval invariant and equality with
[scalar lifting](ZstdDenseRead.md) under the respective
capacity conditions. The lane trace has exactly the supplied
widths. A schedule uses their sum in threshold comparisons
and their length in dependent comparison rounds, assuming
one mask count is available before the next round. Strides
are products of the remaining radices and can be precomputed.

## Controls and failures

[ZLanesStudy](../ZLanesStudy.lean) checks ten schedules on three layouts at three
positions in every region. Of 3,270 lookups six fail as
intended. Both [35] and [5,5] have capacity 36, missing
the three examples in the 37th region of width 128.
At 37 regions [5,6] has adequate capacity with eleven
comparisons in two rounds. [1,1,1,1,2] takes six comparisons
in five rounds. Reproduce [ZLanes](Data/ZLanes.csv) with `lake exe ZLanesStudy | cmp - Research/Data/ZLanes.csv`.

An abstract lane may read a different boundary. Instruction
selection, table replication, reduction costs and memory
behavior are outside the comparison model. The executable
lists specify masks and their counts.
