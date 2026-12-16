# Try the installed tree and then the earliest fresh origin

[BookPolicy](../RCompress/Formats/Zstd/Templates/BookPolicy.lean) first recognizes a compatible stored tree. Otherwise compute the earliest origin from the largest byte and test every literal against its lower endpoint. If that test fails, no later origin can repair it. This removes the need to scan the full menu of books at encoding time.

The reference contains multiple list scans. An implementation can maintain the extrema while collecting literals, then test the prior and earliest origin with those statistics. A failed paired proposal leaves the general literal codec responsible for the section.

[KPPickStudy](../KPPickStudy.lean) reports eligibility and chosen origin in [KPPick](Data/KPPick.csv). Reproduce with `lake exe KPPickStudy | cmp - Research/Data/KPPick.csv`.
