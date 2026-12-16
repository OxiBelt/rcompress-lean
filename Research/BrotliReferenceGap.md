# A discrete gap below full static capacity

[CapacityGap](../RCompress/Formats/Brotli/Reference/CapacityGap.lean) exploits the power-of-two population. Below the maximum it is at most 16,384, which costs more capacity than losing one of 255 transforms at the full population. A zero depth contributes zero words under the dictionary grammar.

The argument counts addressable slots, including duplicate and empty transformed values. It is a reach bound only. The later necessity question must account for identical content at other addresses.

[LVMassStudy](../LVMassStudy.lean) records the checks in [LVMass](Data/LVMass.csv). Reproduce with `lake exe LVMassStudy | cmp - Research/Data/LVMass.csv`.
