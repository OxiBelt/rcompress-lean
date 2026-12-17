# Exact sources for the final fill

[RepackCosts](../RCompress/Algorithms/Reservation/RepackCosts.lean) writes t for incoming length and k for final occupancy. The old history contributes k−min(k,t) bytes. The staged packet contributes its final min(k,t) bytes. The remaining capacity−k cells are zero. The proof gives the source address of every slot. For a contiguous implementation the old part may require two physical slices because it is cyclic.

[NXChargeStudy](../Experiments/NXChargeStudy.lean) checks 430,102 old-history positions, 1,010,010 incoming positions and 579,218 padding slots in [NXCharge](Data/NXCharge.csv). Distinguish the actual bytes needed from the cost of physically realizing the destination. No scalar versus vector throughput claim follows from the partition. Reproduce with `lake exe GrowthCommitStudy NXCharge | cmp - Research/Data/NXCharge.csv`.
