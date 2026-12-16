# Fill partial issues between successive copies

After the first physical issue, place up to w−1 remaining literals
in the currently open group. Emit the next ten-byte copy and
repeat while copies remain. Put leftover literals at the end.
This consumes capacity that would otherwise be stranded when the
next copy forces a new group.

[LearnedRunSpread](../RCompress/Formats/Deflate/Learned/LearnedRunSpread.lean) reduces a literal list to the verified constant-capacity
jump operation. With one used lane and no further copies, the
additional issue count is the quotient of m by w. Induct on
the remaining copies and subtract up to w−1 literals before
each step. This placement argument depends on interchangeable zeros.
Reordering arbitrary input data would require a separate proof.

[JLongSpreadStudy](../JLongSpreadStudy.lean) changes the width, number of copies and number of
remaining literals. The grouped and spread columns sum over all
tested literal counts up to the listed maximum. Reproduce
[JLongSpread](Data/JLongSpread.csv) with `lake exe JLongSpreadStudy | cmp - Research/Data/JLongSpread.csv`. Total issues change from 75,770 to 74,767
in this synthetic sweep. Per-workload results matter more than
the sum.
