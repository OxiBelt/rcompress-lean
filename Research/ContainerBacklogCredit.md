# Resource accounting at a private suspension

The [boundary](ContainerFramePauses.md) and
[active chunk](ContainerActiveChunk.md) laws separate the
completed part of a stream from an in-flight word. Recover
that prefix through the original byte grammar. The resource
machine has executed exactly its located chunks, with every
completed encoded body admitted. The stored validator is
the reduced layout fold of the same prefix.

[BacklogCredit](../RCompress/Formats/Container/BacklogCredit.lean)
proves this correspondence without requiring final approval.
For each post-header state, let K be the starting allowance,
J the current credit and C the declared cost of all complete
chunks so far. Then

    K = C + J = total decoded chunk-bank bytes + J
    current collected resource volume + J ≤ K.

The resource volume includes the open collection's pending
data. The charge counts metadata and hidden resources as
well. Equality follows by folding the exact transition
charge under the successful execution relation. The layout
machine can still fail when more input arrives. An active
chunk contributes to the encoding buffer but has not
spent any decoded credit through the external consumer yet.

[LBacklogStudy](../LBacklogStudy.lean) tests 5,229 pauses at
seven budgets. There were 1,298 failures, 358 boundaries and
3,048 in-progress words, with the others in the signature
phase. It independently parses the completed prefix and
replays the original transition sequence, comparing export,
layout and credit. In the shared-dictionary fixture a
1,003-byte allowance falls short. With 1,004 the maximum
charge reaches 1,004. Replay [the table](Data/LBacklog.csv)
with `lake exe LBacklogStudy | cmp - Research/Data/LBacklog.csv`.

The equations count logical byte volumes. The collected
resource and chunk bank can represent overlapping data.
They do not bound temporary parse values, allocator headers,
dictionary state, number of zero-length chunks or the
memory pinned by external slices. Keep the charged streaming
state private until all archive closing checks pass.
