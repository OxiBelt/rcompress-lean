# A bijection between accepted keys and outputs

[ProjectedKeys](../RCompress/Formats/Zlib/Preset/ProjectedKeys.lean) defines the key set and output set using independent admission witnesses. Reconstruction is partial outside the accepted-key set. The proof of injectivity first obtains two legal expansions, uses their restored outputs, and invokes the fixed-parse equivalence between byte equality and touched-history equality.

This is the essential justification for returning ambiguity without materializing both outputs. Equal output length and matching trailer are insufficient. A weaker representation that merges two accepted keys could silently turn a valid conflict into an apparent singleton.

[NDClassStudy](../Experiments/NDClassStudy.lean) enumerates all 256 two-symbol histories of length eight at six distances and six match lengths. [NDClass](Data/NDClass.csv) counts repeated successful candidates separately from distinct results. Reproduce with `lake exe ProjectTraceStudy NDClass | cmp - Research/Data/NDClass.csv`.
