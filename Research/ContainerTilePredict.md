# Predict the mixed extent from two leading bits

Recovering the extent by scanning [mixed intervals](ContainerTileAggregate.md)
repeatedly evaluates cumulative counts. A leading
position k = floor(log₂ i) almost localizes the rank i.
The tempting claim that only two extents occur in
each such bucket is false. Indices 16, 19 and 28
all have leading position four, yet decode to extents
six, seven and eight.

## A smaller interval

Split the bucket at three times 2^(k−1), using the
next bit. For i < 4 return i directly. For larger
codes start at

    j = 4                            when k = 2
    j = (409 k + 59) >> 8            otherwise.

If the second bit is one and k is outside
{2,8,13,55,60}, increment j. [TilePredict](../RCompress/Formats/Container/TilePredict.lean) implements the
five exceptions with one constant mask. The kernel
checks inequalities at all 126 half-bucket endpoints,
and `second` proves the bit test implements the split.
For every 65-bit index this places i in
[O(j),O(j+2)). A comparison with O(j+1) then returns
j or j+1. The resulting interval is unique. Returning
extent 104 means an unused rank.

A straightforward port can determine k with a
leading-zero count or its equivalent. For a split
65-bit input handle the high bit explicitly. In
particular k = 64 must not become a shift by 64
on a 64-bit operand. The theorem counts a single
final cumulative-boundary comparison, without
assuming the cost of obtaining that boundary.

## Discovery and replay

[TPredictStudy](../TPredictStudy.lean) reconstructs approximate base indices from
the [budget inverse](ContainerTileBudget.md). It
tries a restricted set of scaled slopes and finds
the selected fit at shift eight. It then compares
with a linear search at the bucket edges and around
every contained transition. Of 547 distinct probes
within buckets, 295 require the higher candidate.
Thirty-seven buckets have three possible extents
before the second-bit split. The small slope search
is a synthesis heuristic. Correctness uses the
independent interval inequalities.

Replay [TPredict](Data/TPredict.csv) with `lake exe TPredictStudy | cmp - Research/Data/TPredict.csv`.
