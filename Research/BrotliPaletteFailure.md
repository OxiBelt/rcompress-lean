# Why a palette request fails

[SupportFailure](../RCompress/Formats/Brotli/Snapshots/SupportFailure.lean) follows failure back to an unseen stamp at zero remaining capacity. At this point the existing entries together with the new stamp give a witness that any covering list must be larger than the bound. That exact witness size persists when unwinding past both hits and earlier insertions.

This justifies switching to an alternative representation immediately. The impossibility applies to a fixed cap on distinct representatives. Other representations or a larger cap can still encode the same original sequence.

[MKRejectStudy](../Experiments/MKRejectStudy.lean) uses repeated forward and backward runs of each support size through 64, with capacities 0 through 66. For the empty support the largest-failing-cap column in [MKReject](Data/MKReject.csv) uses zero as a placeholder. Its rejection count is zero. Reproduce with `lake exe PaletteDiscoveryStudy MKReject | cmp - Research/Data/MKReject.csv`.
