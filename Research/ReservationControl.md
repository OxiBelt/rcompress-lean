# A chronological controller with no historical list

[CursorSchedule](../RCompress/Algorithms/Reservation/CursorSchedule.lean) reverses the selected plan once. The executable controller stores future capacities and the most recent held, transient and cumulative amounts. An existential earlier prefix witnesses the relation to the original plan. Already issued events need no runtime list. The end condition means the last capacity has been allocated, even if it has not yet filled.

[NWStateStudy](../Experiments/NWStateStudy.lean) iterates the controller across 4,096 plans and eight further positions per horizon in [NWState](Data/NWState.csv). The bill is checked at min(window,output length). The experiment includes the empty queue and zero window. Reproduce with `lake exe ReservedRingStudy NWState | cmp - Research/Data/NWState.csv`.
