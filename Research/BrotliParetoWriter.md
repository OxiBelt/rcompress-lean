# Preserve the shortest stream at every key budget

[PolicyOutputs](../RCompress/Formats/Shared/Search/Trade/PolicyOutputs.lean) connects the materialized index to the complete file entry point. For repeated requests, use Frozen.store once and obtain its view. Use the row bills for accounting. The completed Lean study checks all bank limits before comparing the selected streams with a common reference.

[MAWriteStudy](../Experiments/MAWriteStudy.lean) trains on twelve examples, then verifies the output for all 35 generated words and two rejected requests. [MAWrite](Data/MAWrite.csv) reports the modeled charge for the training workload and the observed byte count for the full evaluation. For a zero cap, setup is zero and target work is 279,680. At a local cap of 4,194,304 bits, a query-only objective gives 136,448 setup events, 261 query events and 11,067,392 aggregate key bits. With setup weighted four to one, those counts become 6,144, 242,834 and 516,096. No fixed winner follows.

Compiler inspection on the pinned toolchain placed the frontier selection before installation and the rank builder outside Entry.ask. The proof covers output equality and reservation bounds. The compiler's costs remain outside the theorem. Reproduce the full staged campaign with `lake exe BrotliInstallStudy MAWrite | cmp - Research/Data/MAWrite.csv`.
