# The smallest false refusal of a memory-only rule

[ExcessGrowth](../RCompress/Algorithms/Reservation/ExcessGrowth.lean) first proves validity whenever d ≤ a and vd ≤ r. The bill up to the predecessor j is at most j(j+1)/2 and therefore at most jv. Adding v stays within r(j+1)/d. Uniform feasibility forces r ≥ 4d, proving that no earlier failure is possible. With factors 5, 6 and 4 the proposed [5] spends five at first demand, while the unique feasible optimum [5,1] spends one and then six cumulatively. At six the direct [6,1] succeeds. Lean checks the small oracle answers.

[NOFailureStudy](../Experiments/NOFailureStudy.lean) locates the first failing demand in [NOFailure](Data/NOFailure.csv). Retain the full fallback for cases outside the [universal guard](ReservationExactGuard.md). The cheapest memory-only history can be unrealizable even if its terminal price appears attractive. Reproduce with `lake exe GrowthBinaryStudy NOFailure | cmp - Research/Data/NOFailure.csv`.
