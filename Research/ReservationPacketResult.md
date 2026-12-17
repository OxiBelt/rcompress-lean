# Full first-error and remaining-credit agreement

[ReserveReplay](../RCompress/Algorithms/Reservation/ReserveReplay.lean) inducts on the complete token stream with arbitrary initial history. It applies the [single-token equivalence](ReservationHistoryMatch.md) and reuses the reference suffix law. The first unsuccessful token ends evaluation. A successful tape contains the same appended output, and its released state is exactly the starting scheduled history extended by those bytes.

[NWRoundStudy](../Experiments/NWRoundStudy.lean) pairs literals, valid and invalid matches with six credit positions against the independent token feeder in [NWRound](Data/NWRound.csv). Tests include zero-length and too-long copies and simultaneous range and budget failures. There is no native performance inference. Reproduce with `lake exe ReservedPacketStudy NWRound | cmp - Research/Data/NWRound.csv`.
