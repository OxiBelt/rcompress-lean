# Project a physical ending from a tolerant one

[PaddingWitness](../RCompress/Formats/Container/Profiles/PaddingWitness.lean) preserves a tolerant footer state through trailing padding. A strict reader invalidates a previously final footer on every further chunk. If the tolerant state is still final, the most recent chunk determines whether the strict state can also be final. Once either has accumulated a conclusive failure, the corresponding projection stays invalid. The first repeat pointer is unaffected.

[NKLastStudy](../Experiments/NKLastStudy.lean) compares each transition against a separate physical-last footer check on six kinds of positioned input in [NKLast](Data/NKLast.csv). This invariant is about the footer predicate. Valid chunk ordering and the exact directory must still be checked. Reproduce with `lake exe ProfileMonitorStudy NKLast | cmp - Research/Data/NKLast.csv`.
