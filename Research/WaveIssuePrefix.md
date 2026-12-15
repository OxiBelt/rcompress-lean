# Exact visible output after every operand

## Visibility is determined by task lengths

Scan the selected plan with an integer i. If i is strictly below
the first task length, the waiting count is i. Otherwise remove
that task, subtract its length and continue. The empty plan
reports zero. This arithmetic specification does not inspect
the assembly state, source byte values or descriptor machinery.

[IssuePrefix](../RCompress/Algorithms/Waves/IssuePrefix.lean) proves the partial case by extending a reversed buffer
without changing the consumer. In the completed case apply
the [one-issue law](WaveIssueFold.md) and continue with the
remaining tasks. `prefixState` holds for every valid prefix,
including the empty prefix and fully consumed streams. Both
the retained suffix and the consumer's state use exactly
the complete scalar prefix of length i−waiting(tasks,i).

## Meaning of the delay

Here one incoming operand represents one output byte. Visibility
changes at issue completion. This is a measure of pending output
bytes after each operand, independent of wall time. It excludes
the parsing or planning needed before the selected tasks become
available, network packet boundaries and any external consumer
buffer. It can be used to constrain an already chosen pipeline.

[WPartialStudy](../WPartialStudy.lean) replays 398 Pareto plans and checks the exact bytes,
suffix and count on 21,538 nonempty prefixes across six widths.
17,036 are partial and 4,502 commit bytes. The largest observed
lag is 31 at width 32. Reproduce [WPartial](Data/WPartial.csv) with `lake exe WPartialStudy | cmp - Research/Data/WPartial.csv`.
