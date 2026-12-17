# Sharp frontier cardinality at every depth

[MaximumFront](../RCompress/Algorithms/Reservation/MaximumFront.lean) uses the [cardinality identity](ReservationCardinality.md). At the first endpoint n is a power of two, so all interior bits are clear. At the last endpoint every significant bit is one and only the final threshold survives. A zero ceiling again has a single empty history. This proves the earlier linear-in-depth size bound is sharp.

[NVPeakStudy](../Experiments/NVPeakStudy.lean) records the arithmetic extremizers in [NVPeak](Data/NVPeak.csv). A single endpoint control can miss most of the available policies if it happens to use the sparse end of the depth range. Include both in future performance experiments. Reproduce with `lake exe GrowthShiftStudy NVPeak | cmp - Research/Data/NVPeak.csv`.
