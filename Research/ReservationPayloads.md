# Regardless of packet boundaries

[BatchAgreement](../RCompress/Algorithms/Reservation/BatchAgreement.lean) defines the observable state explicitly. The induction composes [array delivery](ReservationArrayCuts.md) across any finite list. Splitting or combining chunks, including introducing empty chunks, leaves those observations unchanged. This property concerns the history after delivery. A streaming API must retain its declared output timing and memory limit.

[NXBytesStudy](../Experiments/NXBytesStudy.lean) compares 906,800 lookup positions in [NXBytes](Data/NXBytes.csv). At the DEFLATE ceiling the input contains 65,573 bytes, passing the first full window twice. The largest packet-size control is 65,536. The nominal bill is deliberately the same across partitions, leaving physical replacement work to the separate cost study. Reproduce with `lake exe GrowthCommitStudy NXBytes | cmp - Research/Data/NXBytes.csv`.
