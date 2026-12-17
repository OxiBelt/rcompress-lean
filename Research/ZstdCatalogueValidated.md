# Keep a prepared table tied to its validation contract

[ValidatedStore](../RCompress/Formats/Zstd/Catalogue/ValidatedStore.lean) stores the tree and a proposition witnessing compilation. The indexed type fixes the policy, including the assignment function and repeat rule. Retain that association in a future port. If registry assignments or external dictionary buffers change, rebuild the affected snapshot or revalidate it before doing lookups. The pure model has immutable contents and does not specify concurrent replacement.

[NHSealStudy](../Experiments/NHSealStudy.lean) checks both strict and assigned behavior at boundary IDs with four constant test values in [NHSeal](Data/NHSeal.csv). Mutating a source in a new installation is distinct from changing the policy of an existing store. Reproduce with `lake exe CatalogueStreamStudy NHSeal | cmp - Research/Data/NHSeal.csv`.
