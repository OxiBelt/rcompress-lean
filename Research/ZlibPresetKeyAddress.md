# One bounded address plan for all accepted histories

[HistoryPlan](../RCompress/Formats/Zlib/Preset/HistoryPlan.lean) constructs an ordered address set once from the token list. When enough output has accumulated to displace the initial window, no later token can add an initial address. Each candidate then reads the corresponding positions in its frozen, most-recent-first history. The extracted values equal the exact output key.

The current list-backed image needs conversion to an array before indexed extraction. A production representation could keep that reverse index resident. This cost is separate from the number of requested addresses and the cost of maintaining an ordered set.

[NDMarkStudy](../Experiments/NDMarkStudy.lean) varies distances and gaps and then appends long repeats after the initial history has ceased to matter. [NDMark](Data/NDMark.csv) records actual marker visits and insertions. Reproduce with `lake exe ProjectTraceStudy NDMark | cmp - Research/Data/NDMark.csv`.
