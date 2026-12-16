# Merge efficient suffix orders exactly

[ProbeRankStep](../RCompress/Algorithms/Waves/ProbeRankStep.lean) represents a candidate by a concrete permutation and its
rank profile. The empty key list has the one empty order and
two zero coordinates. For a nonempty list, choose each possible
first key, erase it from the remainder and filter the sample list.

Every lifted entry is a valid order by the permutation law.
For completeness decompose any competitor by its head, find a
covering child, then use the [monotone update](LZProbeTransfer.md)
and final pruning. This preserves the complete efficient set
without comparing incomplete orders with different remaining keys.

[JStepStudy](../JStepStudy.lean) builds child results from permutation enumeration and
checks the final merge against the independent quadratic oracle.
Reproduce [JStep](Data/JStep.csv) with `lake exe JStepStudy | cmp - Research/Data/JStep.csv`. The candidate count at the parent
excludes child construction. A parent with wider child frontiers
may receive many more than one entry per key.
