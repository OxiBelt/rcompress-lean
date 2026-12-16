# Recover an ordinary spelling from repeated bindings

[RepeatedBinding](../RCompress/Formats/Brotli/Reference/RepeatedBinding.lean) descends the actual Static derivation to the dictionary in which the local reference succeeds. All preceding dictionaries are identical to it, so the very same local reference succeeds in the first dictionary. This proof does not need to inspect transformed output bytes.

The column called earliest in [LVRepeat](Data/LVRepeat.csv) from [LVRepeatStudy](../LVRepeatStudy.lean) is the earliest occurrence of the corresponding local slot across repeated bindings. Other local slots may generate identical output even earlier. A later example exhibits just that distinction. Reproduce with `lake exe LVRepeatStudy | cmp - Research/Data/LVRepeat.csv`.
