# Constructing an actual byte witness

[PairLanguage](../RCompress/Formats/Brotli/Snapshots/PairLanguage.lean) chooses the first actual tag inducing each recovered child, converts the tag to a byte and recurses on the tails. The resulting word has the requested length even for an impossible proposal. Comparing the reconstructed observation with the proposal distinguishes valid inputs. Reconstructing a mask witness cannot recover arbitrary original payload bytes.

For the exact oracle, start with the sole empty pair. At each larger length, enumerate every possible child language and prepend the current pair of head flags. This is a finite but rapidly growing reference algorithm. Use it only for small inputs and verification of the rank order.

[MIListStudy](../Experiments/MIListStudy.lean) checks every returned representative against both feasibility and direct scalar flags in [MIList](Data/MIList.csv). The changed-payload column comes from 128 additional probes per state and length. Reproduce with `lake exe MaskLanguageStudy MIList | cmp - Research/Data/MIList.csv`.
