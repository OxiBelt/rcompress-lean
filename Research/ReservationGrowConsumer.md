# Fuse an output consumer with the scheduled decoder

[GrowingPackets](../RCompress/Algorithms/Reservation/GrowingPackets.lean) factors the driver into the reader, a chunk consumer and drain. The consumer law requires that processing a chunk from the state for x yields the state for x followed by that chunk. Induction tracks the mathematical delivered prefix across arbitrary packet cuts. At completion the pending array is empty and the final state is returned only after validating the suffix.

A count or fixed-width accumulator need not retain all prior output. It still needs history for future matches and storage for the private current batch. This pure theorem cannot roll back external effects. A caller that sends provisional bytes to an irreversible destination needs its own validation or transaction policy.

[OASplitStudy](../Experiments/OASplitStudy.lean) compares a count and an order-sensitive modular fold on eight cuts per echo under each policy in [OASplit](Data/OASplit.csv). This small fold serves only as a control. Lossless equality is a separate instantiation. Reproduce with `lake exe GrowingStreamStudy OASplit | cmp - Research/Data/OASplit.csv`.
