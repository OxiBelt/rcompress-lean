# Rolling suffix storage for the joint parser

## Age-based rows

In the [backward table](DirectTable.md) the next step at i
reads only positions j>i. Save later rows in a circular array
with age one denoting the most recently written row. The age
of j is then exactly j−i. Compute all proposals for i before
overwriting the oldest retained row. At the starting position
return the freshly computed row directly. This avoids requiring
a slot for the final answer and admits zero slots on empty input.

[SuffixRing](../RCompress/Algorithms/Waves/SuffixRing.lean) uses the [verified relative index](WaveRelativeIndex.md).
`invariant` proves both array size and the meaning of each live
age after any number of completed steps. `preserved` gives list
equality including tag selections and tie order. A sufficient
allocation is min(max(1,maxLength),remaining output bytes).
`Enough` also accepts any smaller horizon known to contain the
displacements of all relevant edges.

## Scalar accounting

Number of slots is not resident byte count. Each slot holds a
variable antichain. The current implementation stores tag and
token lists with possible shared tails. A live path can retain
older material after the slot that originated it is reused.
Do not quote the horizon as a memory bound on reconstructed
paths or on the source index.

[PRingStudy](../PRingStudy.lean) compares every live ring row and all selected answers
on six sources and six match ceilings, each repeated at four
widths. The 144 controls yielded 194 solutions. At the final
position ring slots hold 2,076 labels in aggregate against
29,252 in full tables, excluding the separate current row.
The row and slot columns of [PRing](Data/PRing.csv) apply to each of four
widths. The label and solution columns sum those widths.
Reproduce with `lake exe PRingStudy | cmp - Research/Data/PRing.csv`.
