# A bounded-lookahead frame with an explicit byte guarantee

[BudgetFrame](../RCompress/Formats/Zstd/Templates/Schedule/BudgetFrame.lean) folds the packet operation through the partition and adds the frame header once. All emitted bytes have a single route witness. The corresponding optimum lower bound compares like-for-like with exactly the same W. The upper bound also retains the six-byte header plus input plus three bytes per block fallback.

The list driver accepts a whole source for reproducibility. The [local packet theorem](ZstdSchedulePacket.md) is the contract for an implementation that releases each batch. Availability of the final indicator and input buffering belong in any latency comparison.

[KQCarryStudy](../KQCarryStudy.lean) reports actual lengths and both upper controls in [KQCarry](Data/KQCarry.csv). Reproduce with `lake exe KQCarryStudy | cmp - Research/Data/KQCarry.csv`.
