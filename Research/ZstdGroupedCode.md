# Route Zstandard candidates by state projections

## Five routing choices

[GroupedCode](../RCompress/Formats/Zstd/Reverse/GroupedCode.lean) uses fixed-width arithmetic to combine small
projections of the encoding state. The 64-bit mix
multiplies by 1,099,511,628,211 and XORs with the next
field plus one. It is only an address for the
[compatible grouping](WavePreferenceKey.md). No
injectivity assumption is used.

| Mode | Key inputs | Preference calls | Ordinal budget | Occupied buckets summed |
| --- | --- | ---: | ---: | ---: |
| 0 | Constant | 547,288 | 613,475 | 65 |
| 1 | Compact header and delayed lengths | 42,884 | 47,811 | 810 |
| 2 | Deferred offsets alone | 21,538 | 24,806 | 1,369 |
| 3 | Header and target distances | 3,044 | 6,561 | 2,645 |
| 4 | Header and complete pending entries | 1,508 | 4,891 | 3,058 |

## Workload effects

[HCodeStudy](../HCodeStudy.lean) runs five sources at width eight, allowance
sixteen and depth three. On the period-four input,
mode 1 uses fewer full tests than mode 2. On the
binary input that order reverses. Mode 4 produces more
occupied buckets and spends additional key arithmetic.
Inspect the separate workloads in [HCode](Data/HCode.csv) using `lake exe HCodeStudy | cmp - Research/Data/HCode.csv`.

When comparing against the ungrouped list use its
preference count alone. The reconstruction budget of
mode 0 is overhead of the grouped variant with one
key. Reported counts omit allocator, table and key
construction costs.
