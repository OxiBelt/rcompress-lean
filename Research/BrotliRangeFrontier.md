# The support frontier on standard rows

[SummaryFrontiers](../RCompress/Formats/Brotli/Snapshots/Order/SummaryFrontiers.lean) compares two objectives, logical support transfers and additional support-row bytes. Zero-length inputs tie exactly. On positive lengths below 18 the raw scan is weakly cheaper and needs no table. For longer rows both options are nondominated. The final emitted fields agree for any admissible row and any cap.

| Per-row cap | Rolling rows | Original-label reads | Mask reads | Mask writes | Total |
|---|---|---|---|---|---|
| 0 | 0 | 2,043,968 | 0 | 0 | 2,043,968 |
| 32 | 8 | 2,035,904 | 908 | 320 | 2,037,132 |
| 64 | 10 | 2,020,544 | 1,872 | 640 | 2,023,056 |
| 128 | 12 | 1,957,056 | 4,244 | 1,408 | 1,962,708 |
| 256 | 19 | 1,053,888 | 23,914 | 7,680 | 1,085,482 |
| 512 | 21 | 13,504 | 36,910 | 11,776 | 62,190 |

The aggregate assumes serial processing with a reusable cap. The 512-byte configuration includes 10,088 word updates and 10,034 page support queries. Two 2,048-position rows account for much of the change between the last two caps. Packing and loop costs and the common optimizer were not benchmarked.

[MSProfileStudy](../Experiments/MSProfileStudy.lean) computes charges for the same inputs and verifies that the standard population sizes imply a zero correction for these periods. [MSProfile](Data/MSProfile.csv) retains every row and cap. Use the per-row figures before applying any workload frequency model. Reproduce with `lake exe RangeCostsStudy MSProfile | cmp - Research/Data/MSProfile.csv`.
