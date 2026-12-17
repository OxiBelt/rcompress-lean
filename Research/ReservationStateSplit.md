# Initial histories and byte-consumption splits

[ReserveStream](../RCompress/Algorithms/Reservation/ReserveStream.lean) starts from an empty allocation and accepts a prior history by the same update loop as output. Induction on the input list lifts [one-byte correctness](ReservationSinglePut.md). List fold composition proves the stronger literal state equality across splits. The price of a nonempty supplied history is included in the same demand coordinate as further output.

[NWLoopStudy](../Experiments/NWLoopStudy.lean) varies every cut of the selected inputs and compares full arrays, cursors, occupancies and controllers in [NWLoop](Data/NWLoop.csv). This baseline initializes even a large dictionary sequentially. A consumer using direct seeding needs a separate charge and initialization proof. Reproduce with `lake exe ReservedPacketStudy NWLoop | cmp - Research/Data/NWLoop.csv`.
