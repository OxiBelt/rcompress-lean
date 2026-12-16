# Carry both literal statuses backward

## A boundary inside a sequence

Use one [record](ZstdRepeatRequirement.md) for zero preceding
literals and one for any positive count. The empty suffix
accepts both. A prepended literal forces the positive case
regardless of any still earlier prefix. A copy resets the
literal count for its successor, so only the fresh case is
relevant there. Propagate that condition backward twice,
at counts zero and one, using the [inverse operation](ZstdDemandStep.md).

[BoundaryPair](../RCompress/Formats/Zstd/Reverse/BoundaryPair.lean) proves the token equations, an exact nonemptiness
test and stability of pairwise coverage under the same
tagged extension. Slot coverage is computed separately
for the two statuses with the [two-model test](ZstdDemandOrder.md).
A literal carries a zero tag. Any other literal tag is
invalid. A match tag is its offset value.

## Controls

[YPairsStudy](../YPairsStudy.lean) uses 2,000 incoming distance, spelling and outgoing
requirement combinations. 800 retain at least one possible
status. For three concrete histories per case there are
112 differences between the two statuses. All 18,000
comparisons against forward resolution and the extra
literal step agree. Reproduce [YPairs](Data/YPairs.csv) with `lake exe YPairsStudy | cmp - Research/Data/YPairs.csv`.

The pair is sufficient for one assignment of tags. A
union over assignments can admit histories that cannot
be expressed by one pair. Keep alternative labels until
valid dominance or exact equivalence justifies pruning.
