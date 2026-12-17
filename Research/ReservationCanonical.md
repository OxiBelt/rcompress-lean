# One representative per efficient policy

[CompletePolicies](../RCompress/Algorithms/Reservation/CompletePolicies.lean) replaces k by D(J(v,k))−1. By the [pivot equality interval](ReservationPivot.md) this gives the same predecessor. The result is still below L(v) because the chosen predecessor is below v and the jump is bounded by depth at the following capacity. Consequently every equivalent group has a retained final index.

[NUListStudy](../Experiments/NUListStudy.lean) compares with explicit duplicate removal in [NUList](Data/NUList.csv) and independently solves 121 transformed budgets. The output consists of histories, so its storage depends on both the number of points and the event count per history. A lower-storage implementation can keep only the selected indices. Reproduce with `lake exe GrowthFrontierStudy NUList | cmp - Research/Data/NUList.csv`.
