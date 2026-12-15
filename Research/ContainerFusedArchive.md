# Erase the old queue from active chunk state

The [routed chunk proof](ContainerArchiveDispatch.md)
selects a scanner from the state preceding the
current chunk. An implementation keeping that
state until the whole chunk completes can retain
an obsolete queue of earlier headers even after
those headers have matched. [FusedArchive](../RCompress/Formats/Container/FusedArchive.lean) removes the
reference from the active body case.

## State and correctness

While reading the length, keep the current cursor
and pending varint. Once the length fits, separate
the queue from the remaining layout control. The
active body stores the offset, control, execution
state, exact incoming length field and current
bounded subparser. For directory input that
subparser owns the live comparisons. There is
no additional field for the old layout and its
queue. A temporary rejection case represents
unreachable reference states with excessive
declared lengths.

The erasure map commutes with each byte step
and finalization. This transfers the earlier
chunk sequence theorem. The new frame consumer
then checks the signature and flags and closes
the actual archive sink. `accepted` characterizes
success by an independent structural witness,
per-chunk admission, resource execution, finality
and exported data. `all` proves full-limit
equality with the ordinary extractor.

A port should pass control fields separately
to the body phase. Retaining a closure over the
original layout can undo the intended savings.
Even after erasure the current row matcher may
retain its expected header, unmatched promises
remain live, ordinary bodies are buffered and
the archive machine stores resources.

## Replay

[QArchiveStudy](../QArchiveStudy.lean) exercises 152 input and policy pairs,
including optional hash-key settings, dictionary
references, multipart continuation and damaged
directory copies. Of these, 104 pass. It compares
6,984 cuts at the full cap and varying smaller
caps, checks singleton packets and performs
6,832 edits. A total of 6,404 edits reject,
while the remaining 428 still parse and execute.
Every answer matches both the whole archive
projection and the existing packet reader's
credit result where applicable.

Replay [QArchive](Data/QArchive.csv) with `lake exe QArchiveStudy | cmp - Research/Data/QArchive.csv`.
