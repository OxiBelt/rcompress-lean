# Exact benefit of skipping an intermediate allocation

[JumpPrices](../RCompress/Algorithms/Reservation/JumpPrices.lean) compares two [scheduled invoices](ReservationCharge.md). If capacity increases, the earlier held size plus the new held size fits the nominal peak and the previous bill plus the new size fits the nominal cumulative charge. This relation is transitive. A direct transition materializes the final array once. For two consecutive increases x < y < z the separate replacement price is y+z and the fused one is z.

[NXInvoiceStudy](../Experiments/NXInvoiceStudy.lean) sums 570,766 avoided replacement slots in [NXInvoice](Data/NXInvoice.csv). These charges exclude ordinary writes that occur while the ring does not grow. They are accounted for separately below. Reproduce with `lake exe GrowthCommitStudy NXInvoice | cmp - Research/Data/NXInvoice.csv`.
