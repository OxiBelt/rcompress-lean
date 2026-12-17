# Ascending writes preserve every source

[ResidentDouble](../RCompress/Formats/Brotli/Snapshots/Order/ResidentDouble.lean) updates destinations from left to right. The two addresses read at j are j and j+w. Both lie at or beyond the first unmodified position. This argument only uses address order, so it applies even to malformed arrays and codecs that lose information.

With values 1, 2 and 4 at width one, the correct first slot is 3. A reverse pass updates the second to 6 first, then ORs 6 into 1, giving 7. That adds a label from beyond the requested interval. For a vector implementation, read a batch before writing it and keep batches ascending. The equivalence does not guarantee physical buffer reuse by a specific backend.

[MRScanStudy](../Experiments/MRScanStudy.lean) checks every partial sweep and records reverse-scan failures in [MRScan](Data/MRScan.csv). Reproduce with `lake exe RangeMasksStudy MRScan | cmp - Research/Data/MRScan.csv`.
