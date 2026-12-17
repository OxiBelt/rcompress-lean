# Price a clipped transfer exactly

[CompactRequests](../RCompress/Algorithms/Reservation/CompactRequests.lean) counts all destination slots on growth and every cursor visit on a stable update. Both formulas reduce to one minimum. In particular a growing destination already ignores any input prefix that cannot survive. At stable capacity c the new cost is min(n,c) and the saving is n minus c with saturating subtraction.

The amount saved refers only to ring write requests. The full incoming data can still be needed for delivery and checksums. [OCPriceStudy](../Experiments/OCPriceStudy.lean) exercises both branches and checks the strict inequality test against actual transfer traces in [OCPrice](Data/OCPrice.csv). Reproduce with `lake exe CompactReaderStudy OCPrice | cmp - Research/Data/OCPrice.csv`.
