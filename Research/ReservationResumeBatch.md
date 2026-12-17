# Continuation after a fused sequence

[ScheduledCuts](../RCompress/Algorithms/Reservation/ScheduledCuts.lean) strengthens the [sequence equality](ReservationTokenSeries.md) with preservation of a concrete executable state, including the remaining reservation queue. It proves a round trip for any token sequence with a legal declarative expansion. This is independent of which match finder supplied the tokens.

[NXRoundStudy](../Experiments/NXRoundStudy.lean) explicitly invokes further literal, valid copy, out-of-range distance and overlong copy requests from each returned state in [NXRound](Data/NXRound.csv). The state sequences produce 107,688 bytes before those follow-up queries. Reproduce with `lake exe GrowthTransferStudy NXRound | cmp - Research/Data/NXRound.csv`.
