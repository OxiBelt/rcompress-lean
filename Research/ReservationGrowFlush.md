# Commit one batch at an output boundary

[GrowingDelivery](../RCompress/Algorithms/Reservation/GrowingDelivery.lean) feeds the staged array directly to the batch transfer. It returns the ring and controller together so an implementation can share the one route calculation. The bank records the previous logical size as its new delivered count. Use this step only after the candidate output is within credit.

A growth can skip several serial reservations. The controller remembers their serial bill to maintain the every-prefix bound. The actual batch writes only its destination on growth. [OAFlushStudy](../Experiments/OAFlushStudy.lean) checks repeated empty and nonempty boundaries through saturation in [OAFlush](Data/OAFlush.csv), measuring retained capacity separately from occupancy. Reproduce with `lake exe GrowingBankStudy OAFlush | cmp - Research/Data/OAFlush.csv`.
