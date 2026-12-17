# Reconstruction commutes with conflict classification

[KeyTransfer](../RCompress/Formats/Zlib/Preset/KeyTransfer.lean) generalizes the argument beyond checksums. Empty key sets cannot hide an output by coverage. A unique key reconstructs a unique output by totality and determinism. Distinct keys preserve ambiguity only under the stated injectivity. This last condition cannot be dropped, even if the reader never fails.

The reader may be partial on other inputs because only admitted keys reach reconstruction. This separates the proof from any arbitrary behavior on invalid standalone keys. It is not a claim about decoding a supplied unvalidated projection.

[NDTransferStudy](../Experiments/NDTransferStudy.lean) uses an injective reversal with an appended byte and a constant counterexample. [NDTransfer](Data/NDTransfer.csv) records both outcomes and the number of candidate slots in a complete traversal. Reproduce with `lake exe ProjectResultStudy NDTransfer | cmp - Research/Data/NDTransfer.csv`.
