# All certified schedules complete the output fold

## Fill one issue

Let a task cover a nonempty byte interval. Accumulate incoming
operands in reverse order, with an exact count and no sink update
until the last one arrives. `fill` in [IssueFold](../RCompress/Algorithms/Waves/IssueFold.lean) proves the suffix
simulation for an arbitrary partially assembled interval.
Reversing at completion gives the original operand order. Use
the [history lemma](WaveBoundedIssue.md) and the substitution
criterion to show that materialization returns exactly these
bytes. The append law for history suffixes makes the committed
state the correct initial state for the next issue.

Induction over the schedule proves `complete` for any left-fold
byte consumer and seed. Each step composes the produced bytes
by the left-fold append law. The result contains exactly the
scalar consumer output, the retained suffix and zero pending
tasks and operands. The consumer can be order-sensitive. It
does not need an associative parallel form.

## Transfer and checks

Use this interface for output collectors or incremental checks
when the relevant adapter has proved its fold law. A fused
implementation still has to account for intermediate descriptors
and possible failure before the last task. A final successful
state does not by itself bound time to first output.

[WFinishIssueStudy](../WFinishIssueStudy.lean) applies an order- and position-sensitive digest on every
enumerated short plan at two initial seeds. Across 17,771 plans
and 73,493 issues, all 35,542 final states agreed with direct
scalar folding, including history, empty task list and empty
buffer. Reproduce [WFinishIssue](Data/WFinishIssue.csv) with `lake exe WFinishIssueStudy | cmp - Research/Data/WFinishIssue.csv`. The universal fold theorem
supplies byte equality independently of digest collisions.
