# Four code-length tables cover every pair of unit leaves

[UniversalPairs](../RCompress/Formats/Deflate/Coupled/UniversalPairs.lean) uses two zero gaps of lengths i and 255 − i. A zero gap
of length one or two uses direct zeros. Three through ten use
17. Eleven through 138 use one 18. At 139 through 148, first
write 138 zeros. Use 16 for a residual of three through six
because the previous value is then zero. Otherwise emit the
short residue as in the first cases. For larger gaps split
at 117 and use two long runs.

The four tables keep width 1 at price one and use either a
single other leaf for 18 or two depth-two leaves for 18 and
the extra command. Each terminator and the distance leaf use
the unit width. The same shortcut with 16 at the beginning of
an isolated gap would repeat the wrong value or lack a prior
value.

[KCWideStudy](../KCWideStudy.lean) runs the width interpreter before round-trip testing.
[KCWide](Data/KCWide.csv) records the extra symbol, gap commands and header charge.
A future implementation needs two lengths, a table choice and
bounded command emission for this small source class. Reproduce with `lake exe KCWideStudy | cmp - Research/Data/KCWide.csv`.
