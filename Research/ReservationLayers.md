# Bound the number of events per doubling

[LayerCount](../RCompress/Algorithms/Reservation/LayerCount.lean) uses the increase (a−d)x/d measured against the starting x, a lower bound on every later increase in the same group. Accumulating B increases supplies at least another x. The block argument avoids approximations to logarithms and does not require exact multiplication of real-valued sizes.

[NMLogStudy](../Experiments/NMLogStudy.lean) records both the actual first doubling and the bound in [NMLog](Data/NMLog.csv). The block size is a sufficient ceiling on the event count. It need not be the earliest doubling time on an individual path. Reproduce with `lake exe ReservationJointStudy NMLog | cmp - Research/Data/NMLog.csv`.
