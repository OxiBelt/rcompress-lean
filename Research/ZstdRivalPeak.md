# The strongest rival must have a different origin

[TwoThreats](../RCompress/Formats/Zstd/Templates/Schedule/Robust/TwoThreats.lean) computes the maximum after assigning zero to the excluded key. Benefits are nonnegative, so this handles the all-zero case. Equal benefits at two distinct keys must both count. Multiple occurrences of one key must never become a spurious rival.

If V is the ordinary optimum, the worst regret of a real path is n−V plus the best rival's benefit. Every path leaving some exit other than a chosen highest-benefit key exposes that highest benefit. Only the strongest key itself can offer a strict improvement on this bound.

[KRPeakStudy](../KRPeakStudy.lean) compares the masked calculation with a list omitting the key in [KRPeak](Data/KRPeak.csv). Reproduce with `lake exe KRPeakStudy | cmp - Research/Data/KRPeak.csv`.
