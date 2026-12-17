# Preserving context order with prepared pages

[CompleteTable](../RCompress/Formats/Brotli/Segmentation/CompleteTable.lean) leaves page positions aligned with the compiled dictionary list. With a context map, promote exactly the selected occurrence, erase it by index and keep the relative order of all other positions. Without a map, use the existing order. A missing context or binding fails at the same point in both interpretations.

Consume the ordinal by the capacity of each preceding dictionary. The selected dictionary sees the residual index even when earlier entries have zero capacity. Induction on the remaining list transports the per-page proof through this search. Selection and search can each traverse the binding list. Reusing one word table must still preserve every logical occurrence and its transform count.

[MGBitsStudy](../Experiments/MGBitsStudy.lean) exercises absent, empty and partially invalid maps, including repeated bindings with identical data. It compares to direct ordering followed by the baseline lookup in [MGBits](Data/MGBits.csv). Every successful output has an independent static-reference derivation. Reproduce with `lake exe BrotliSnapshotsStudy MGBits | cmp - Research/Data/MGBits.csv`.
