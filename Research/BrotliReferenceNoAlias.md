# Eliminate all aliases for the three-byte witness

[UniqueLastWord](../RCompress/Formats/Brotli/Reference/UniqueLastWord.lean) first restricts the base length by positive dictionary capacity. It then inducts over the first 63 unchanged dictionaries. A first-branch reference would preserve four output bytes, so the static derivation must advance. In the last dictionary the local uniqueness theorem determines the exact ID.

The proof rules out all alternatives in the static hit relation. The probe list in [LVTarget](Data/LVTarget.csv) from [LVTargetStudy](../LVTargetStudy.lean) is a regression suite sampling near word, rank and binding transitions. It carries no completeness assumption. Reproduce with `lake exe LVTargetStudy | cmp - Research/Data/LVTarget.csv`.
