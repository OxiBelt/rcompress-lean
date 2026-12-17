# Advance only when the live allocation fills

[AdvanceControl](../RCompress/Algorithms/Reservation/AdvanceControl.lean) compares the currently used count with the held capacity. When there is room, stay on the same reservation. If the queue is empty, remain at the full ceiling. Otherwise take the next entry and update all three amounts. The proof shows this move is from exactly the current demand, with a strictly larger capacity and no prior wraparound.

[NWStepStudy](../Experiments/NWStepStudy.lean) exercises offline, minimax, ordinary powers and one-reservation controls through 131,072 in [NWStep](Data/NWStep.csv). One large reservation at the start can be a poor growth policy. It is included to check the transition logic independently of price feasibility. Reproduce with `lake exe ReservedRingStudy NWStep | cmp - Research/Data/NWStep.csv`.
