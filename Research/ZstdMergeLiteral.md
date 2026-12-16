# Account for the missing zero-literal command

## Reading the transitions backwards

Suppose commands (L,v,x) and (0,1,y) become one
command (L,v,x+y) in the optimistic assignment.
Focus on the literal column. The old machine first
consults code zero on suffix state s and then the
symbol of L. The new one consults only the symbol
of L on s.

The final states need not agree. Charge the new path
the [earlier-context penalty](../RCompress/Cost/QuotientGap.lean)
for its state relative to the old one. [MergeLiteral](../RCompress/Formats/Zstd/Reverse/MergeLiteral.lean) verifies
the resulting inequalities against the entire literal
table. There are four incoming classes and 36 symbols
for an interior pair. In a terminal pair the successor
is zero and one transition initializes the state without
an update fee. Its lower bound is four bits, compared
with three internally. The unchanged L extra field
cancels and the removed zero count has no extra bits.

## Exact local witnesses

[ULitStudy](../ULitStudy.lean) checks where each local bound is attained.
Class one and literal code one attain a net three-bit
saving internally. Terminal class zero and code zero
give four. Reproduce [ULit](Data/ULit.csv) with `lake exe ULitStudy | cmp - Research/Data/ULit.csv`. These figures
only compare the literal column. The offset field and
the changed match length require separate bounds.
