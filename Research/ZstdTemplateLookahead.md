# Four two-block schedules reduce to one extra comparison

[TreeComparison](../RCompress/Formats/Zstd/Templates/TreeComparison.lean) considers two raw blocks, raw then fresh, fresh then raw, and fresh then reuse. Redundantly installing the same table twice cannot improve upon reuse. If the local policy installs immediately, its best continuation is already included. Otherwise only the installation followed by reuse might improve it.

The price proof is independent of word values. To implement the alternative, verify that the book covers both chunks, use raw only when appropriate and retain the frame limits. This two-block result does not settle arbitrary changes of book or the next cut.

[KPBenchStudy](../KPBenchStudy.lean) compares all four numeric totals at the threshold and through 128 KiB in [KPBench](Data/KPBench.csv). Reproduce with `lake exe KPBenchStudy | cmp - Research/Data/KPBench.csv`.
