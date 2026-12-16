# Which phases have a wire parameter

[LegalParameters](../RCompress/Formats/Brotli/Scalars/LegalParameters.lean) separates signed reachability from the unsigned parameter representation. For M equal to 2097152 only residues below 32768 or at least 2064384 are available. A successful residue in this ring has a unique encoding. In every smaller ring all residues occur.

This is a constant-size test once the two phases and the modulus are known. [LSParamStudy](../LSParamStudy.lean) marks all reachable residues by an exhaustive parameter sweep and compares every entry, including the gap endpoints, in [LSParam](Data/LSParam.csv). Reproduce with `lake exe LSParamStudy | cmp - Research/Data/LSParam.csv`.
