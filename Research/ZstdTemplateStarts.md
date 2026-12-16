# Checking the left ends of the selected tables

[PriceStarts](../RCompress/Formats/Zstd/Templates/PriceStarts.lean) checks ten ordinary quotes on the eight published distributions. This is much smaller than evaluating every possible distribution at each of ten origins. The distinction matters because the first is sufficient to prove an exact execution cost for this policy.

Do not substitute this check for the [unrestricted lower tests](ZstdEightEndpoints.md). It does not compare the selected quote with an unknown better distribution. The fixed-table proof needs only a lower bound on what that same writer can emit at a later point.

[KPLeftStudy](../KPLeftStudy.lean) compares the two realized endpoint sizes in [KPLeft](Data/KPLeft.csv). Reproduce with `lake exe KPLeftStudy | cmp - Research/Data/KPLeft.csv`.
