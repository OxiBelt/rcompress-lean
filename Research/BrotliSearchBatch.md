# Derive workload rates from repeated byte targets

[JointThreshold](../RCompress/Formats/Shared/Search/Share/JointThreshold.lean) defines a workload directly on lists of byte strings. Each job computes a rate using its actual affix and dimension checks. A finite sum over the group then gives the input to the gap theorem, with no assumption that all classes see the same requests.

The proof requires repetition of the same list. It says nothing about the predictive accuracy of a previously trained distribution. [LZBothStudy](../Experiments/LZBothStudy.lean) verifies the computed credit and choices on the standard transform families in [LZBoth](Data/LZBoth.csv). Reproduce with `lake exe BrotliFileStudy LZBoth | cmp - Research/Data/LZBoth.csv`.
