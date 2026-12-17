# First failures in the fused decoder

[ScheduledPacket](../RCompress/Algorithms/Reservation/ScheduledPacket.lean) leaves the [private token process](ReservationPacketResult.md) unchanged. After success it releases exactly one tape using the final-destination method. Failure returns immediately. The proof works with arbitrary valid starting histories and identifies the output list with the declarative expansion, including overlap.

[NXDecodeStudy](../Experiments/NXDecodeStudy.lean) compares the fused and byte-loop implementations on two-token sequences and several credit positions in [NXDecode](Data/NXDecode.csv). A total of 664 positive cases had different physical ring layouts. Both methods spent the same credit and exposed the same retained bytes. Reproduce with `lake exe GrowthTransferStudy NXDecode | cmp - Research/Data/NXDecode.csv`.
