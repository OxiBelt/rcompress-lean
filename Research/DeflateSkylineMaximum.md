# Realize the minimal per-length capacity in the actual solver

[SkylineMaximum](../RCompress/Formats/Deflate/Learned/SkylineMaximum.lean) tracks a specific length through the full activation trace.
When another length enters, filtering it contributes the empty
list. At the matching step the new contribution is the complete
bank frontier for that length and there is no prior contribution.
This argument rules out accidental duplication as well as missing
members.

The bank width bounds the filtered list. Applying the
[mandatory selector lower bound](DeflateLearnedProfiles.md)
to the executable picker on the same extreme input proves
equality. The lower bound assumes its full 32 KiB history budget.

[JSkyMaximumStudy](../JSkyMaximumStudy.lean) compares the actual scalar and network graph traversals
at ten widths. Reproduce [JSkyMaximum](Data/JSkyMaximum.csv) with `lake exe JSkyMaximumStudy | cmp - Research/Data/JSkyMaximum.csv`. The terms column
includes the literal. For planning candidate memory, compute
the capacity separately for each active length and distinguish
it from the number of outgoing suffix labels.
