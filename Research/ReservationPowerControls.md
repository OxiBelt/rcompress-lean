# Formula controls at adjacent power boundaries

[BinaryControls](../RCompress/Algorithms/Reservation/BinaryControls.lean) uses the [bit count formula](ReservationPrice.md). At 2^k−1 the minimum is twice the ceiling minus k and the depth is k. At 2^k for positive k the minimum is twice the ceiling minus (k+1), with the same depth. The kernel checks 65,520 writes in 15 events at 32,768 and 16,777,192 in 23 events at 8,388,608. The claims count fully materialized replacement slots.

[NOSweepStudy](../Experiments/NOSweepStudy.lean) compares with ordinary clipped powers and checks the [first and final indexed events](ReservationEvent.md) in [NOSweep](Data/NOSweep.csv). At each chosen positive power the finite optimum saves k slots against the powers schedule. Arbitrary-precision values exercise the formulas at k = 127. No corresponding physical memory allocation is attempted. Reproduce with `lake exe GrowthBinaryStudy NOSweep | cmp - Research/Data/NOSweep.csv`.
