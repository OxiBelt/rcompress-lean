# Skip discovery when the suffix already covers the seed

[SparseDiscovery](../RCompress/Algorithms/Checkpoint/SparseDiscovery.lean) uses the seed of the complete bill. It accounts for local bytes already produced before each copy, which the maximum distance alone ignores. When the seed fits within k every demand lies in the retained portion. Otherwise the trace is nonempty and k is strictly less than the maximum distance. At least one token inspection then occurs.

[NFFastStudy](../Experiments/NFFastStudy.lean) varies literal leads before groups of repeated copies in [NFFast](Data/NFFast.csv). A long literal lead can render all later references independent of the original source. No discovery pass is needed even when the maximum distance itself is large. Computing or validating the summary remains separate. Reproduce with `lake exe CheckpointScanStudy NFFast | cmp - Research/Data/NFFast.csv`.
