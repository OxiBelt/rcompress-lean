# Removing dependencies can reuse every issue cut

## Supplied output as a schedule lower bound

For a direct issue of width w, an operation is admitted only
if its source and the issue width permit its position. A
literal keeps only the width constraint. Replacing a block
by its actual output bytes therefore preserves every issue
size. [PlainIssues](../RCompress/Algorithms/Waves/PlainIssues.lean) transports any legal direct schedule on an
equal-length operation stream to that supplied stream.

The greedy direct plan on supplied bytes is optimal. Its
scan is a constant-capacity jump and charges exactly
ceil(n/w) issues for w positive. This cost models committing
bytes already available from raw storage or a repeated
symbol. Parsing, broadcasting, dictionary work and memory
traffic remain outside the issue count.

## Controls

[ZPlainIssueStudy](../ZPlainIssueStudy.lean) exercises six widths and thirteen lengths. The
dependency-heavy path emits one literal then distance-one
bytes. All original partitions work on the supplied stream.
At width 16 and length 63 the immediate output takes four
issues compared with 63 for the original unmodified
backward chain. Reproduce [ZPlainIssue](Data/ZPlainIssue.csv) with `lake exe ZPlainIssueStudy | cmp - Research/Data/ZPlainIssue.csv`. A dependency
rewrite may also improve the original chain. Measuring the
cost of fetching direct data is a separate question.
