# Counting marks in a half-open interval

[WordDistance](../RCompress/Algorithms/Reservation/WordDistance.lean) specifies a count using the list of positions in [i,i+k). The implementation reads individual bits and keeps a running total and probe count. Adjacent interval counts add exactly. Between consecutive marked prices the left-inclusive, right-exclusive interval contains precisely one mark. This endpoint choice keeps the root at rank zero.

[NPCountStudy](../Experiments/NPCountStudy.lean) compares against explicit lists and an arithmetic formula for evenly spaced marks in [NPCount](Data/NPCount.csv). It charges 295,750 reads across the controls. A word-level version may have different costs at partial-word endpoints. Reproduce with `lake exe GrowthRanksStudy NPCount | cmp - Research/Data/NPCount.csv`.
