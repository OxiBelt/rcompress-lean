# Four bits are necessary and sufficient

[SignatureMinimum](../RCompress/Formats/Zlib/Preset/SignatureMinimum.lean) allows an arbitrary deterministic reader of the saved value and query. If two pairs share a saved value they must agree for every query. Applying this to the eleven concrete witnesses gives an injection of the eleven-element set into the state space. The upper bound is the actual tier comparator.

The lower bound assumes the pair is completely summarized before the question arrives. Extra side information, a fixed smaller set of headers, or another access to the original data changes that problem. It does not imply that every application needs a table of pair codes.

[NBMinimumStudy](../Experiments/NBMinimumStudy.lean) tests a deliberately lossy modulo encoder over capacities one through seventeen. [NBMinimum](Data/NBMinimum.csv) counts collapsed pairs and disagreeing questions. The theorem covers all save functions, beyond this particular encoder. Reproduce with `lake exe PresetTierStudy NBMinimum | cmp - Research/Data/NBMinimum.csv`.
