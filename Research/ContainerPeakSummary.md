# A composable summary for both sides of a directory

## Derivation

Use a block of ordinary chunks and padding between two gaps.
Let H be its mass of copied header bytes, P its peak while
accumulating from an empty queue, and F its peak when starting
with exactly the promised headers of this block. For a chunk
adding h bytes with interrupted charge x, the triple is

    (h, max(h,x), h+x).

Header h arrives at the end on the accumulating path. On the
discharging path it remains pending across the body. Join two
summaries in physical order by

    H = H1 + H2
    P = max(P1,H1+P2)
    F = max(F1+H2,F2).

[PeakSummary](../RCompress/Formats/Container/PeakSummary.lean) proves associativity, a two-sided empty identity on valid
summaries, and equality to both directed folds. Offset relocation
leaves all three values unchanged since the amounts depend on
copied bytes and lengths. Both directional maxima are monotone
under taking sublists with the same per-chunk charge.

`observable` characterizes abstract interchangeability by equality
of triples. An empty continuation observes both maxima. A right
summary of zero mass with a sufficiently high peak exposes the
difference in H. The observer ranges over valid *numeric* contexts.
This is not a bit lower bound for a given archive grammar.

## Work, evidence and transfer

Each join uses three additions and two maxima. The two maxima can
be computed independently. A range tree can group the joins in
any association that preserves physical order. A left scan and a
right scan suffice for all single gaps. Neither the cost of
extracting lengths from compressed bytes nor the machine cost of
wide sums is captured by this count.

[MPeakStudy](../MPeakStudy.lean) obtains an independent value by summing the headers on
each possible side for each chunk. At every cut it combines the
two linear scans, relocating the right-hand rows by 16,384. The
63 rows in [MPeak](Data/MPeak.csv) include 6,033 cut checks and both empty and
nonempty padding. Reproduce with `lake exe MPeakStudy | cmp - Research/Data/MPeak.csv`. A future planner should
store all three quantities or provide a separate source of mass.
