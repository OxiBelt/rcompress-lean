# How to spend six and then three every two cuts

[AlternatingCharges](../RCompress/Formats/Zstd/Templates/Schedule/Robust/AlternatingCharges.lean) specifies each narrow chunk as copies of the low value followed by one high value. The length includes the last byte.

| Batch | Chunks (length, low, high) | Prior | Exit | Excess at cap six |
|---|---|---:|---:|---:|
| Initial | (26,240,255) | absent | 240 | +6 |
| Reset | (21,0,15), (36,188,203) | 240 | 0 | −1 |
| Renewal | (30,240,255) | 0 | 240 | +4 |
| Padding | empty chunk | 240 | 240 | 0 |

The reset has a competing high-credit table as well as the old one. That interaction makes it a useful regression case for the distinct runner-up comparison. Neither reset nor renewal alone establishes a tight repeatable gap.

[KRCycleStudy](../KRCycleStudy.lean) reports each charge and actual decoder transfer in [KRCycle](Data/KRCycle.csv). Reproduce with `lake exe KRCycleStudy | cmp - Research/Data/KRCycle.csv`.
