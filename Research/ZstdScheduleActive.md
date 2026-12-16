# Only positive free-reuse gains need proposals

[NewTree](../RCompress/Formats/Zstd/Templates/Schedule/NewTree.lean) defines active origins only when P exceeds R. The extension at origin a adds P−R to the best old saving at a and prepends the mark with the suffix count. For a new installation, first test whether that whole saving covers H(a). If so, store the net saving. Otherwise retain the common ticket.

The comparison uses total continuation savings. Checking only P−R against the fee would reproduce the two-block failure. Test affordability before subtracting on naturals, since a truncated negative price could incorrectly attach an infeasible path to a zero value.

[KQBidStudy](../KQBidStudy.lean) records net savings and reconstructed mark counts in [KQBid](Data/KQBid.csv). Reproduce with `lake exe KQBidStudy | cmp - Research/Data/KQBid.csv`.
