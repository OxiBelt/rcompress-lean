# At most sixteen possible origins on a nonempty block

[ActiveOrigins](../RCompress/Formats/Zstd/Templates/Schedule/ActiveOrigins.lean) computes the lower and upper constraints separately. The ascending integer range has length max(0,upper+1−lower) and uses the proof of the 240 cap for safe conversion to the origin type. One observed byte alone constrains the interval to at most sixteen starts.

Empty input has no such witness. Every origin covers it, so the enumeration can contain all 241 entries. Test profitability before using an interval as a fixed-size edit list. The activated-work proof addresses this separate case.

[KQWindowStudy](../KQWindowStudy.lean) compares the full ordered lists, including gaps wider than the alphabet window, in [KQWindow](Data/KQWindow.csv). Reproduce with `lake exe KQWindowStudy | cmp - Research/Data/KQWindow.csv`.
