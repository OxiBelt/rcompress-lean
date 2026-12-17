# Independent relational semantics and state transfer

[ReservePrice](../RCompress/Algorithms/Reservation/ReservePrice.lean) links [packet agreement](ReservationPacketResult.md) to [the LZ expansion relation](../RCompress/Spec/LZ.lean). A successful result gives the precise remaining output credit and the scheduled state after loading the returned bytes. The new ring stays inside the ceiling and retains exactly the specified suffix, independently of which legal schedule was used.

[NWPriceStudy](../Experiments/NWPriceStudy.lean) tests selected copies and literal controls under three growth policies in [NWPrice](Data/NWPrice.csv). Retained length, padding and the largest legal lookup need separate tests. The study performs no direct wire-format parsing. Reproduce with `lake exe ReservedPacketStudy NWPrice | cmp - Research/Data/NWPrice.csv`.
