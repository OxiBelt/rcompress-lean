# A single pass over strict thresholds

## Merge the two coordinate streams

Sort the [charged literal limits](ZstdContextLimits.md)
and the trailing positions in ascending order. If the
first run lies strictly below the first limit, fold its
price into the accumulated maximum. It must also be
eligible at every later limit. Otherwise no remaining
run can affect the first limit. Check its charge against
the maximum, then retire the limit. For equal positions
the second rule applies.

[TrailingSweep](../RCompress/Formats/Zstd/Joint/TrailingSweep.lean) proves each step against all constrained pairs.
An empty maximum means no earlier position applies.
The returned logical decision agrees with exhaustive
testing even on coincident thresholds and negative
charges. The recursive implementation consumes one
fuel unit per step and starts with the two lengths added.
It may reject early or stop when no constraints remain.

## Work controls

[ZLineStudy](../ZLineStudy.lean) covers 1,400 small and extreme signed instances.
The 52,640 possible pairs compare with 5,290 actual
sweep iterations on this grid. The constructed worst
case has all 73 run positions below its five limits and
attains 78 iterations. Reproduce [ZLine](Data/ZLine.csv) with `lake exe ZLineStudy | cmp - Research/Data/ZLine.csv`.

A sweep iteration may compare coordinates, update the
maximum or test a price. These are not equal-cost
machine operations. The bound starts from sorted inputs.
