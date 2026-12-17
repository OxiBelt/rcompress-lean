# Infer a history transfer charge from lengths

[MaterializedCost](../RCompress/Algorithms/Reservation/MaterializedCost.lean) uses a fully materialized replacement model. On growth from x to y cells, charge one event, y initialized slots, y writes including copied and fill cells, y live cells and x+y transient cells. At stable capacity charge one put request per delivered byte, with no replacement. The definition uses counts from the two arrays. A separate theorem derives them from cumulative output and the schedule.

This model exposes a weakness of stable serial updates. A batch longer than a full ring overwrites its own initial writes before the next read. With a 1,008-byte ceiling the fixture has 10,056 such requests under each policy. The original interpreter still performs them. A suffix-only implementation could skip them. No speed measurement is implied.

[OBBillStudy](../Experiments/OBBillStudy.lean) covers zero-length batches, saturation and large arrivals in [OBBill](Data/OBBill.csv). Exclude decompression, delivery, allocator internals and elapsed time from these charges. Reproduce with `lake exe GrowthQuoteStudy OBBill | cmp - Research/Data/OBBill.csv`.
