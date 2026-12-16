# Bound the price of the combined match length

## Avoid assuming regular band growth

Let W(x) denote the number of extra bits for length x
and m(x) the minimum update width across the three
match classes. For lengths x and y at least three with
sum at most 131,074, [MergeMatch](../RCompress/Formats/Zstd/Reverse/MergeMatch.lean) proves both inequalities

    W(x+y) + 2 ≤ W(x) + W(y) + m(x)
    W(x+y) + 8 ≤ W(x) + W(y) + m(x) + m(y).

For each ordered pair of the 53 bands, use the greatest
possible sum, clipped to the table maximum. A kernel
check covers 2,809 pairs. Monotonicity of extra width
lifts the check to the entire rectangle. No assumption
of monotonicity is needed for the update fee.

The terminal case has no new update and only the
earlier old update. Internally the merged update costs
at most six bits. Both inequalities reserve another
bit for a possible increase of earlier charges and
leave at least one bit of net saving.

## A sharp corner

[UMatchStudy](../UMatchStudy.lean) instead enumerates every possible pair of length
bands and every band intersecting their sum. This gives
3,994 triples for each of the three ordinary successor
classes and the terminal case. The minimum is one bit
in each case, with two attaining triples. The first
witness merges 34 and 33 into 67. Its length extras
increase from zero to four. Reproduce [UMatch](Data/UMatch.csv) with
`lake exe UMatchStudy | cmp - Research/Data/UMatch.csv`. The encoder must also respect the stricter total
source limit before merging.
