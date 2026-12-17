# Intermediate commits and final elision

[IntermediateCommit](../RCompress/Algorithms/Reservation/IntermediateCommit.lean) uses [fused decoding](ReservationDecodeBatch.md) for every group with a successor and the [final method](ReservationLastPacket.md) for the last one. This separation keeps the history valid for all future references while omitting work that cannot affect an observation. Failure discards the aggregate result. The total-memory model must still include output construction across groups.

[NYRunStudy](../Experiments/NYRunStudy.lean) checks 6,528 successes and 71,872 rejected combinations of lengths, distances, windows and credit in [NYRun](Data/NYRun.csv). A trailing empty packet is legal, but in this simple adapter it prevents eliding the preceding nonempty release. The nonempty partitioner avoids this issue. Reproduce with `lake exe ScheduledRawStudy NYRun | cmp - Research/Data/NYRun.csv`.
