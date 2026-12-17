# The complete minimax solver

[MinimaxPlan](../RCompress/Algorithms/Reservation/MinimaxPlan.lean) first builds the [offline curve](ReservationOffline.md), then finds the [least allowance](ReservationMinimax.md) and solves the transformed budget one final time. The cheapest terminal policy under this cap exactly implements the secondary objective. A feasible schedule with smaller worst loss would contradict minimality of the allowance. An equal-loss schedule with smaller terminal bill would contradict the last solve.

[NSOnlineStudy](../Experiments/NSOnlineStudy.lean) checks all stopping points in [NSOnline](Data/NSOnline.csv). At 32,768 and factors 2, 3, 4 the worst excess of 32,753 first occurs at demand 32,767. Its terminal cost is 98,272. The minimum terminal cost without this objective is 65,520. In rows with zero maximum, earliestWorst is a sentinel of zero. Reproduce with `lake exe GrowthMinimaxStudy NSOnline | cmp - Research/Data/NSOnline.csv`.
