# Enumerate every legal assignment independently

[AssignmentOracle](../RCompress/Formats/Zstd/Catalogue/Allocation/AssignmentOracle.lean) generates the full Cartesian power before checking injectivity and the implicit default. The correspondence proof turns an arbitrary legal function into its vector of images and recovers function equality even off the source set. This establishes coverage of the oracle without assuming a price ordering or the greedy exchange property.

[NJExactStudy](../Experiments/NJExactStudy.lean) compares every legal vector through five source IDs and six offers in [NJExact](Data/NJExact.csv). The small oracle deliberately spends exponential work and storage. Use it for differential testing and retain the histogram route for larger inputs. Reproduce with `lake exe AllocationFileStudy NJExact | cmp - Research/Data/NJExact.csv`.
