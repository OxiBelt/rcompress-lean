# A table can be worth only its own installation price

[RouteCredit](../RCompress/Formats/Zstd/Templates/Schedule/RouteCredit.lean) follows a path until the first marked action. Plain blocks preserve the initial state difference and cost the same. At the first use the most an alternate predecessor can lose is the original installed book's price. Both paths then have identical states. If there is no mark the entire path is independent of the predecessor.

This is the reason the value difference does not accumulate with stream length. The argument needs state to change only on the marked action and the replacement fee to depend on the requested table. It would need revision for a coupled repeat-offset or adaptive sequence-table state.

[KQEntryStudy](../KQEntryStudy.lean) includes attaining examples and the absent-state control in [KQEntry](Data/KQEntry.csv). Reproduce with `lake exe KQEntryStudy | cmp - Research/Data/KQEntry.csv`.
