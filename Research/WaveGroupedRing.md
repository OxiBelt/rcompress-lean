# Preserve the circular solver with sparse selection

## Slot reuse and selection are independent

Take the [equal row transition](WaveGroupedStep.md)
and make it read the same ages from the circular store.
[GroupedRing](../RCompress/Algorithms/Waves/GroupedRing.lean) proves equality after every push by induction.
The existing measured horizon theorem then gives the
same ordered final solutions as the ordinary solver.

The construction permits an arbitrary compatible
state function and list cutoff. Correctness requires
no assumptions about collision frequency, the number
of distinct states or the cost of a map operation.
The extra working storage includes the current input
and its occurrence tags and buckets. Identical circular
buffers alone do not imply equal total peak memory.

[HRingStudy](../HRingStudy.lean) varies seven source lengths, two issue widths
and three index depths. Three cutoffs at each setting
give 126 comparisons of both root lists and completed
solutions. The 20-byte width-eight case reaches 90
root entries at depth five with seven slots. Reproduce
[HRing](Data/HRing.csv) with `lake exe HRingStudy | cmp - Research/Data/HRing.csv`.
