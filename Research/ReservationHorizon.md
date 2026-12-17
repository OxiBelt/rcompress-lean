# Known horizon and uncertain stopping compared directly

[GreedyWindows](../RCompress/Algorithms/Reservation/GreedyWindows.lean) combines the [offline price](ReservationPrice.md) and [online minimax](ReservationRoundedBill.md) formulas. The former minimizes total writes at a fixed horizon, the latter minimizes the maximum additional writes compared with a clairvoyant optimum and then total writes. Both retain every original cap.

[NTWindowStudy](../Experiments/NTWindowStudy.lean) scores event onsets with exact offline prices in [NTWindow](Data/NTWindow.csv). At 32,768 slots under factors 2, 3, 4, accepting 32,752 extra terminal writes reduces maximum regret by fourteen. At 2^24−16, the price increase is just eleven and the reduction is twenty-two. Even near adjacent binary scales the economics change. Ceilings label arithmetic experiments and do not assert native memory availability. Reproduce with `lake exe GrowthDirectStudy NTWindow | cmp - Research/Data/NTWindow.csv`.
