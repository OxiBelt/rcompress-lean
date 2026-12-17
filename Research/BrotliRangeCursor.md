# Combined period, support and incumbent state

[MaskCursor](../RCompress/Formats/Brotli/Snapshots/Order/MaskCursor.lean) carries the mask row, the current optimization state and the number of level doublings. At iteration j, the next unit is j+1. Refresh before querying that unit. This convention handles the initial unit one without any doubling and avoids a speculative refresh after the final trial.

The implementation separates the support row from the incumbent state. Old scale data can be reused until the next crossing. Store the price counters alongside the proposal so each transition receives identical cost information and tie semantics.

[MRMergeStudy](../Experiments/MRMergeStudy.lean) checks each transition against the original scan, including the first inactive period after the useful range. [MRMerge](Data/MRMerge.csv) records the final counter state per workload. Reproduce with `lake exe RangeRowsStudy MRMerge | cmp - Research/Data/MRMerge.csv`.
