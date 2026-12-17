# Arbitrary token packetization

[ScheduledSeries](../RCompress/Algorithms/Reservation/ScheduledSeries.lean) processes the next token packet only after success of the current one. Output credit carries forward with the updated history. Induction applies the [observable correspondence](ReservationObserveBatch.md) and the feeder's append law. This proves output equality for the aggregate request including first faults. A streaming API may already have exposed earlier successful packets before a later failure.

[NXSeriesStudy](../Experiments/NXSeriesStudy.lean) checks all ordered splits of selected four-token sequences with an extra empty packet in [NXSeries](Data/NXSeries.csv). There are 20,445 successes, 56,760 malformed-input failures and 96,045 limit failures. This experiment varies token packet boundaries independently from byte packet boundaries on the wire. Reproduce with `lake exe GrowthTransferStudy NXSeries | cmp - Research/Data/NXSeries.csv`.
