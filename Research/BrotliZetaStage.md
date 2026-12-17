# Page multiplicities in each transform stage

[CountingStep](../RCompress/Formats/Brotli/Snapshots/Order/CountingStep.lean) makes the input a list, so repeated requirements retain their full objective weight. The stage proof partitions the count of one element before applying induction to the remaining list. At k = 0 it agrees with list frequency. At k = n it agrees with direct inclusion tests for bounded masks. A single pass inspects two entries at set-bit destinations and needs no second lookup elsewhere.

Deduplicating labels inside a page is valid because coverage is a set condition. Deduplicating pages across the sample erases terms from the objective. A future implementation can group equal requirements only with their frequencies attached. Grouping the empty mask still requires a count, since every query includes it.

[MOStageStudy](../Experiments/MOStageStudy.lean) repeats each mask one to four times and saves the stage totals, peak counts and distinct-only totals in [MOStage](Data/MOStage.csv). Reproduce with `lake exe ZetaLayersStudy MOStage | cmp - Research/Data/MOStage.csv`.
