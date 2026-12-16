# Charge the two zero strings separately

[ZeroPrefix](../RCompress/Formats/Deflate/Coupled/ZeroPrefix.lean) retains the actual price of code 18 as well as the length
and cost inequalities. The latter force exactly two long commands
when 255 zero positions must fit in 16 bits. Each must cost eight.
With both on one side the literal is at an endpoint. With one
on each side each gap is at most 138, leaving positions 117
through 138 inclusive.

[KCPrefixStudy](../KCPrefixStudy.lean) checks the relaxation for all 256 positions and budgets
12 through 18. At most two long commands can fit in these budgets.
An empty interior is printed as zero in [KCPrefix](Data/KCPrefix.csv). The larger-budget
counts are survivors of necessary inequalities. They do not imply
there are legal headers realizing each count. Reproduce with `lake exe KCPrefixStudy | cmp - Research/Data/KCPrefix.csv`.
