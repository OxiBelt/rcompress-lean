# Two opposing literal thresholds

## Choose the other side of the step

After [lowering the copy count](ZstdCountEvents.md), move
the literal count upward. Stop at i−3c or immediately before
the competing literal fee rises. If the literal count was
already positive the only relevant right-hand limits are
31 and 4,095, shifted down by its key representative. The
first uniform-byte charge has already occurred.

[CountCeilings](../RCompress/Formats/Zstd/Joint/CountCeilings.lean) proves an equal right fee at an admitted stopping
position with no smaller left fee. The prefix still has
space for all copies and the same trailing run. This is
the opposite monotonic direction to that used for the
match count. The two boundary candidates are independent
of which match count was selected.

## Full scalar controls

[ZCeilingStudy](../ZCeilingStudy.lean) checks all positive literal counts through seven
upper limits under both source classes. Across 1,084,416
cases there are 324 evaluated stopping positions. A cap-first
scan of the candidates requires a different boundary 74,938
times. In 1,084,152 cases the covering point is strictly
greater than the original count. Reproduce [ZCeiling](Data/ZCeiling.csv) with `lake exe ZCeilingStudy | cmp - Research/Data/ZCeiling.csv`.

Saturated and coincident boundaries may be filtered or left
as harmless duplicates. Each position still needs to be
checked against the actual paired match budget.
