# Account for every backward search position

A decision at time d may jump j positions and then evaluate the
first position outside the gap. If that is the root, return it
directly. If the jump already covers the root, return an empty
result by the [final-gap theorem](DeflateLearnedLast.md).
Otherwise store the evaluated row and advance time by j+1.

[LearnedWalk](../RCompress/Formats/Deflate/Learned/LearnedWalk.lean) inducts on fuel with the remaining-position bound as an
invariant. N+1 calls suffice from the beginning. Its report gives
the true row count, skipped positions, nonzero jumps and calls.
Jumps cannot exceed either skipped positions or calls. Every
call except a possible final all-skip call produces one row.

[JSweepStudy](../JSweepStudy.lean) uses the same requests for each policy and checks ordered
root equality. Reproduce [JSweep](Data/JSweep.csv) with `lake exe JSweepStudy | cmp - Research/Data/JSweep.csv`. All policies here use
the zero-mask and current-overlap shortcuts. For the dense book
each expands all 216 positions in its workload. The binary policy
skips 906 positions overall but has its own table and arithmetic
cost. A direct port can keep the counters in an iterative loop.
The recursive specification does not certify native stack usage.
