# A cubic identity for repeated Ferment transforms

[EffectCycle](../RCompress/Formats/Brotli/Segmentation/EffectCycle.lean) checks all byte values for the uppercase and XOR equations. A one-byte conversion is idempotent, whereas a two- or three-byte conversion toggles its terminal byte. Neither changes the original leader's requested width. Induction over pieces proves the whole-word identity including short tails.

This is a composition law for consecutive operations with the same mode and no intervening affix change. It does not authorize adding transform sequences to the dictionary wire syntax.

[MECycleStudy](../Experiments/MECycleStudy.lean) records the checks in [MECycle](Data/MECycle.csv). Reproduce with `lake exe BrotliFragmentsStudy MECycle | cmp - Research/Data/MECycle.csv`.
