# A schedule-controlled byte update

[OneReserve](../RCompress/Algorithms/Reservation/OneReserve.lean) requests the next reservation using actual occupancy. If needed, it widens before calling the standard cyclic put. The strict growth proof supplies complete history to the fresh array. Otherwise the current ring continues unchanged until the byte is written. In the saturated case the standard ring proof preserves the newest legal suffix even after arbitrary rotation.

[NWOnceStudy](../Experiments/NWOnceStudy.lean) checks the ring after each byte of varying nonconstant patterns in [NWOnce](Data/NWOnce.csv). Small controls test every legal distance, and larger controls test boundary and interior distances through capacity 4,096. Zero capacity accepts literals with no retained byte. Reproduce with `lake exe ReservedRingStudy NWOnce | cmp - Research/Data/NWOnce.csv`.
