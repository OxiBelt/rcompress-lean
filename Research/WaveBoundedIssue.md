# Bounded issue assembly and retained history

## State between incoming operands

[BoundedIssue](../RCompress/Algorithms/Waves/BoundedIssue.lean) uses a retained byte suffix, a task cursor, the count
and reversed list of operands in the unfinished issue, and
a consumer state. A newly begun issue checks menu membership.
Subsequent operands rely on the preserved active-mode invariant.
A task with zero lanes or more lanes than its mode permits
cannot start. Unexpected operands after the last task fail.
If the incoming operand fills the issue, reverse the temporary
list, perform substitutions and commit its bytes in order.

The address proof is separate from the schedule. `kept` equates
a scalar operand read against the full history and its retained
suffix when its distance fits. `suffix` iterates the identity
through a whole operation list using the suffix append law. A
terminal address beyond the current issue can therefore be
resolved from the retained window under the demand certificate.

## Space and responsibilities

`safe` quantifies over each successful prefix, including partial
issues. Retained history has length at most the supplied cap.
Between pushes the buffer contains at most max(0,w−1) operands
for maximum menu width w. The filling push can use w operands
and temporary substitution tables. These are logical element
counts. They exclude the future task list, user-owned sink,
pending output, traversal stack, temporary reverse lists and
allocation overhead. Only use certified tasks or validate the
task stream and check completion. An arbitrary consumer may
itself retain all output.

## Checks

[WBufferStudy](../WBufferStudy.lean) checks every prefix after adding an operand for six
widths, eight distances and four cap settings. The 11,904
prefixes cover 3,938 issues, with a peak of 31 pending
operands at width 32. Three malformed first-task controls
per plan cover zero lanes, excess lanes and an unavailable
mode. Reproduce [WBuffer](Data/WBuffer.csv) with `lake exe WBufferStudy | cmp - Research/Data/WBuffer.csv`.
