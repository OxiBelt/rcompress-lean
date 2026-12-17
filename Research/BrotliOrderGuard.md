# A bounded deployment for the exact order search

[MaterializedOrder](../RCompress/Formats/Brotli/Snapshots/Order/MaterializedOrder.lean) first discovers the observed masks with cap sixteen. An overflow selects raw masks immediately. Otherwise evaluate compatible periods and the unpaged alternative, retaining the smaller result against raw storage. Each page solver has its own label count and page count guard. The wrapper's semantic proof also covers irregular lengths, where the optimum can be restricted by the absence of a partial-page solver.

The guard limits retained payload. It does not imply a similar peak-memory bound for computing the best order. In particular the full table search still uses a power-of-two number of entries even if a later comparison keeps raw masks.

[MNSuiteStudy](../Experiments/MNSuiteStudy.lean) checks the complete rows and two out-of-range positions on each induced support, including zero entries, near-boundary sizes and more than sixteen distinct masks. The sizes and overflow cases appear in [MNSuite](Data/MNSuite.csv). Reproduce with `lake exe OrderPhysicalStudy MNSuite | cmp - Research/Data/MNSuite.csv`.
