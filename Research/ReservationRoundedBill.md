# The rounded rule is minimax

[KnownHorizon](../RCompress/Algorithms/Reservation/KnownHorizon.lean) sums the prices of maximum endpoints preceding the terminal reservation. For k ≥ 1 these are 2^(i+1)−2 with i from 1 through k−1. Adding v gives the closed form, with the same identity at zero. The rule is definitionally a forward doubling of first demand rounded and clipped at the final ceiling. Lean proves agreement with the earlier [uniform rule](ReservationControls.md) by induction on the executable loop.

[NTPowerStudy](../Experiments/NTPowerStudy.lean) checks selected full depth ranges and larger boundary triples in [NTPower](Data/NTPower.csv). The two objective functions select different paths even though both policies have the same event count. Do not replace the final-reservation objective by the minimax objective without matching the workload. Reproduce with `lake exe GrowthDirectStudy NTPower | cmp - Research/Data/NTPower.csv`.
