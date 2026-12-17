# Fusing growth with the final output transfer

[DirectWindow](../RCompress/Algorithms/Reservation/DirectWindow.lean) chooses the [destination](ReservationDestination.md) from final availability before touching the ring. Stable capacity uses ordinary cyclic puts. A larger destination uses the [single fill](ReservationRepack.md), which incorporates the incoming packet and never writes a transiently required smaller ring. Full buffers may have a different cursor and physical orientation from a byte-by-byte release. Their logical distance map is the proper interface.

[NXGrowStudy](../Experiments/NXGrowStudy.lean) checks the entire cyclic suffix and every candidate distance in [NXGrow](Data/NXGrow.csv). Do not use raw-array comparison to reject a correctly rotated representation. Any consumer exposing internal indices needs a translation law before switching to this method. Reproduce with `lake exe GrowthCommitStudy NXGrow | cmp - Research/Data/NXGrow.csv`.
