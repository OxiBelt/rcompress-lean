# Counting the price of local decisions

[Workload](../RCompress/Formats/Zstd/Templates/Workload.lean) includes three bytes for each block header, a sequence count for each compressed block and six bytes for the frame. In the short layout the paired payload costs floor(n/2)+1. Cancelling fixed terms against the two raw blocks gives the strict crossover.

The study spans lengths 2 through 64 at all 241 origins. The 30,366 first-block ties count repetitions over the second length. These are price scenarios for one fixed applicable book against raw storage. They are not frequency estimates for application data and exclude run-length alternatives.

[KPWorkStudy](../KPWorkStudy.lean) records successes, missed opportunities and worst losses by origin in [KPWork](Data/KPWork.csv). Reproduce with `lake exe KPWorkStudy | cmp - Research/Data/KPWork.csv`.
