# Measure the price reduction on growing search rows

## Separate costs per input

Both algorithms use [grouped pruning](WaveGroupedRing.md).
The first orders complete outstanding records. The
second uses the [canonical pricing state](ZstdPriceNormal.md).
[PriceStress](../RCompress/Formats/Zstd/Reverse/PriceStress.lean) records generated proposals, retained count,
maximum row length, preference calls and the inspection
budget. Unlike some earlier ledgers, retained totals
exclude the terminal seed. All counts concern the
measured graph, at width eight, depth three, allowance
sixteen and seventeen index slots.

| Source and length | Proposals, full to reduced | Peak labels, full to reduced | Full tests, full to reduced |
| --- | ---: | ---: | ---: |
| Period four, 12 | 242 to 242 | 34 to 34 | 148 to 148 |
| Period four, 15 | 1,266 to 1,225 | 142 to 133 | 654 to 660 |
| Binary, 18 | 10,512 to 8,289 | 1,497 to 946 | 6,456 to 6,503 |
| Binary, 24 | 150,201 to 87,843 | 11,702 to 5,477 | 137,169 to 93,508 |
| Binary, 28 | 630,730 to 314,197 | 34,592 to 13,651 | 655,281 to 367,973 |

The period-four and binary cases at lengths eight,
ten and twelve exhibit no count gain. Several middle
cases see fewer proposals yet more comparisons inside
larger equivalence classes. Keep these workloads
separate when deciding whether normalization helps.

## Reproduction and break-even modeling

Run `lake exe IStressStudy | cmp - Research/Data/IStress.csv` for the default [IStress](Data/IStress.csv) from [IStressStudy](../IStressStudy.lean). Use
`lake exe IStressStudy --extended` for the 22 through
28 byte cases. The two limits use proposal, full-test
and ordinal weights (1,1,1) and (10,8,1). The reported
threshold is exclusive. At 28 binary bytes the limits
are four and nineteen units of extra work per new
proposal respectively. The theorem characterizes this
linear expression. No machine or allocator model is
assumed. The bit count of an admitted output is the
same either way.
