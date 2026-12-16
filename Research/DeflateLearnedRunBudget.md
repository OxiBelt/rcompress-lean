# Decide bit, byte and issue caps without search

Saving one extra bit requires one more copy. Use the smallest
copy count compatible with B, clamping subtraction at zero.
The [growth theorem](DeflateLearnedRunGrowth.md) ensures that
no larger count could improve the decoder budget. Test the
two inequalities for that count directly. The byte interface
has its own decision law, since all spellings have equal stored
size.

[LearnedRunBudget](../RCompress/Formats/Deflate/Learned/LearnedRunBudget.lean) proves equivalence to existence of a physical pair.
[JLongBudgetStudy](../JLongBudgetStudy.lean) checks the result against the actual efficient lists over
bit caps 216 through 240, issue caps zero through 72, two
families and eleven widths. It also checks the byte query at
the ceiling of each bit cap. Reproduce [JLongBudget](Data/JLongBudget.csv) with `lake exe JLongBudgetStudy | cmp - Research/Data/JLongBudget.csv`.

Specify the caller's budget units explicitly. Conversion of a
hard bit limit to an upward-rounded byte allowance changes the
constraint. The constant arithmetic decision applies only to
these characterized run families.
