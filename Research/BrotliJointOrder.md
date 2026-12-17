# A cyclic-order constraint explains the exceptional region

[CyclicOrder](../RCompress/Formats/Brotli/Segmentation/CyclicOrder.lean) counts strict descents between adjacent Shift outputs including the last-to-first comparison. No descent occurs for a constant map. At most one descent means the values can be read in weakly increasing order after a suitable cyclic change of start.

The condition was motivated by the byte classes retaining an invertible Ferment summary. The proof compares the structured bitset to the exact finite enumeration and checks every saturated phase. It does not posit independence or a general semigroup classification for other alphabet sizes.

[MCOrientStudy](../Experiments/MCOrientStudy.lean) records the checks in [MCOrient](Data/MCOrient.csv). Reproduce with `lake exe BrotliPhasesStudy MCOrient | cmp - Research/Data/MCOrient.csv`.
