# The least covering request per source

[DemandJoin](../RCompress/Formats/Shared/Masks/DemandJoin.lean) models a need as a word-table key and a requested uniform prefix length. Prefixes at a common key are nested. For example the first eight entries already contain the first three. Taking the maximum preserves every requested hit. Adding the demands instead would allocate excess entries without a corresponding guarantee.

The recursive specification supports independent chunks and arbitrary merge order. An absent key maps to zero. Demand refers to requested limits before clipping by the real row populations, so a smaller cap can be observationally identical after all rows saturate. The later matrix bound accounts for clipping.

[MHMergeStudy](../Experiments/MHMergeStudy.lean) enumerates lists through length five over three keys and three limits. It checks a fourth unused key, reversed lists, two-piece merges and the direct predicate for every proposed limit in [MHMerge](Data/MHMerge.csv). Reproduce with `lake exe SharedPoolStudy MHMerge | cmp - Research/Data/MHMerge.csv`.
