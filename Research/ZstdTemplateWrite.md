# Fresh and inherited paired sections

[PairedSection](../RCompress/Formats/Zstd/Templates/PairedSection.lean) represents a choice by origin and fresh flag. Fresh mode writes tag 2, the selected description and the pair streams. Reuse writes tag 3 without the description. Both modes use a header sized for their actual payload. The resulting tree is the selected one in either case.

A valid proposal includes source membership and, for reuse, the exact previous tree. A caller cannot select reuse because another flat tree has the same price or depth. Keep predecessor validation near the state transition.

[KPEncodeStudy](../KPEncodeStudy.lean) compares section bytes, lengths and recovered state in [KPEncode](Data/KPEncode.csv). Reproduce with `lake exe KPEncodeStudy | cmp - Research/Data/KPEncode.csv`.
