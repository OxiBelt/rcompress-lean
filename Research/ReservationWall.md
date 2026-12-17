# A finite obstruction to underpriced inversion

[InverseObstruction](../RCompress/Algorithms/Reservation/InverseObstruction.lean) writes C = ar(a−d), B = ad(a+d) and K = 2(C+2B+1). Choose v = 2^K. For a ≥ 2d the [halving bound](ReservationLogWalk.md) gives L ≤ K+1. But 2^K > C+(K+1)B, contradicting the [last-bill lemma](ReservationLast.md) when the proposed rate is too small. Lean proves the strict inequality by writing K = 2m and using 2^m ≥ m+1 twice.

[NOBarrierStudy](../Experiments/NOBarrierStudy.lean) runs the actual inverse walks at the selected powers, recording exponents, lengths and failed event positions in [NOBarrier](Data/NOBarrier.csv). The conservative obstruction is a proof device. The arithmetic guard avoids constructing it. Native fixed-width arithmetic cannot in general represent this witness. Reproduce with `lake exe GrowthBinaryStudy NOBarrier | cmp - Research/Data/NOBarrier.csv`.
