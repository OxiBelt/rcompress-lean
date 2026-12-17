# Physical optimality of the guarded order routine

[OptimalRow](../RCompress/Formats/Brotli/Snapshots/Order/OptimalRow.lean) checks the resource limits before building the family or allocating any subset array. A positive unit and at most 32,768 input positions suffice for the page bound. The order routine expects valid input ordinals. It does not inspect every ordinal for admission. The subsequent book adapter provides that guarantee from representation validity.

The proof first transfers the adaptive family guarantee, then rewrites both prices to emitted arrays. The same argument works for the accounting quote used by the full book layer. A zero unit bypasses this solver and invokes a separate unpaged argument.

[MPBytesStudy](../Experiments/MPBytesStudy.lean) checks the limits at 16 and 17 labels and at unit zero, verifies decoded labels via the inverse order, and accounts for 9,198 accepted positional reads. Unavailable result columns are zero in the refused rows of [MPBytes](Data/MPBytes.csv). Reproduce with `lake exe TailSearchStudy MPBytes | cmp - Research/Data/MPBytes.csv`.
