# Count the live states with a balanced decomposition

[PopulationCounts](../RCompress/Formats/Brotli/Segmentation/PopulationCounts.lean) splits an integer into equal low and high halves. The low branch truncates and the high branch shifts. Induction links both halves to the corresponding disjoint index intervals. A proof that all bits outside the domain are zero justifies padding.

A complete balanced tree has logarithmic depth in the number of inspected bits. It still materializes many intermediate subcomputations during kernel reduction. This became a useful negative result when checking the full paired census.

[MCCountStudy](../Experiments/MCCountStudy.lean) records the checks in [MCCount](Data/MCCount.csv). Reproduce with `lake exe BrotliPhasesStudy MCCount | cmp - Research/Data/MCCount.csv`.
