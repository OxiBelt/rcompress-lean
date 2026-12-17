# Enumerating minimax policies

[RegretOracle](../RCompress/Algorithms/Reservation/RegretOracle.lean) enumerates increasing lists ending at v and filters by the original stopping constraints. First minimize the [worst excess](ReservationWorst.md). Then retain schedules meeting that minimum and minimize terminal writes among them. The existence proof works directly with membership in the original finite candidate set. The initial minimum is meaningful only for nonempty feasible sets.

[NSOracleStudy](../Experiments/NSOracleStudy.lean) compares all feasible alternatives through eight in [NSOracle](Data/NSOracle.csv). At factors 2, 3, 4 and ceiling two, both [2] and [2,1] have regret one. The secondary objective selects [2] at cost two. The oracle deliberately repeats expensive stopping computations and belongs only in small-instance checks. Reproduce with `lake exe GrowthRegretStudy NSOracle | cmp - Research/Data/NSOracle.csv`.
