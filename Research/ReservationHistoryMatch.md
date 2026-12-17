# Literal and overlap decisions on a scheduled tape

[ReserveMatch](../RCompress/Algorithms/Reservation/ReserveMatch.lean) checks the distance range, positive distance, copy length and source availability. The [staged-tape proof](ReservationPrivateTape.md) supplies exact admissibility. The underlying tape copy consumes the ring-dependent part and then completes the local recurrence on the output array. The equality covers newly produced bytes serving as sources later in the same copy.

[NWMatchStudy](../Experiments/NWMatchStudy.lean) compares the entire optional tape against a scalar reference in [NWMatch](Data/NWMatch.csv). There are 1,092 literals, 16,266 accepted matches and 43,794 invalid tokens. This layer operates on already decoded tokens. Entropy syntax and framing belong to the codec layer. Reproduce with `lake exe ReservedPacketStudy NWMatch | cmp - Research/Data/NWMatch.csv`.
