# Reporting the first impossible ceiling

[CarryIndex](../RCompress/Algorithms/Reservation/CarryIndex.lean) combines scan exhaustion with [clipping](ReservationClipping.md). A feasible history anywhere above failure f would yield a feasible history at f. Since the last successful table includes f−1, the boundary is tight. All f predecessors have now failed once, and f−1 probes have previously succeeded. Thus the total is exactly 2f−1. The negative return value retains only the obstruction and the count.

[NNCarryStudy](../Experiments/NNCarryStudy.lean) lists failing settings in [NNCarry](Data/NNCarry.csv). For boundaries through ten the preceding solution and every refusal from the boundary through eleven are cross-checked by enumeration. This includes 1,255 negative oracle queries. The flag marks cases with this additional check. Reproduce with `lake exe GrowthTableStudy NNCarry | cmp - Research/Data/NNCarry.csv`.
