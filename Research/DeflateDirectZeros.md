# Two zeros require two direct zero commands

[TwoDirect](../RCompress/Formats/Deflate/Coupled/TwoDirect.lean) inverts the first command in a nonempty zero gap. All
three repetition forms need at least three entries. Even a
previous value of zero cannot shorten this residual. For a
zero-length tail the plan is empty, giving an equality for the
two-entry case.

The first command after the end marker need only consume one
bit for the later lower bound. It might introduce any legal
distance spelling. Keep this tail charge separate from the zero
gap. [KCDirectStudy](../KCDirectStudy.lean) varies previous widths and prices in [KCDirect](Data/KCDirect.csv). Reproduce with `lake exe KCDirectStudy | cmp - Research/Data/KCDirect.csv`.
