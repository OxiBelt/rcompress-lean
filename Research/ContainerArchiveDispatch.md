# Streamed actions preserve archive execution

The [body router](ContainerPayloadRoute.md)
can replace a complete directory by a new debt
value. The archive decoder also needs the effect
of that directory on other components. [ArchiveDispatch](../RCompress/Formats/Container/ArchiveDispatch.lean)
checks that composition against the original
[execution sink](ContainerPacketExecution.md).

## Split the state

Separate layout control and footer tracking from
the pending comparison queue. Ordinary pieces
restore that queue and use the original handler.
For a directory, the control transition depends
on the event kind and the fact that the piece
is not padding. Its payload does not determine
the next order or footer state. Supply the new
reconciled queue and reject dead control states.

The resource machine also checks whether a
previously active resource can stop. The proof
retains that transition and its halt operation.
Skipping the execution check just because a
directory contains no output data would risk
changing acceptance. Directory entries remain
untrusted until the complete file has passed.

## Bounds and qualification

The declared body must fit the cap. Each action
advances the absolute cursor by the **actual**
length-field size plus the declared payload.
`models` relates the action scanner to the
ordinary chunk grammar and the admitted handler.
`repeated` proves equality of the complete
series result. This intermediate composition
can still retain the old selector state throughout
a chunk. The next refinement must remove that
reference before attributing a memory saving
to the end-to-end implementation.

[QActionStudy](../QActionStudy.lean) tests every placement on five input
sizes in both footer conventions. It adds
truncations, extra bytes and changes inside the
frame, varying four input caps and three credits.
The 4,200 cases compare the final offset, control,
remaining credit, finished flag, exported archive
and closing result. The proof relates the entire
state even where the experiment uses projections.

Replay [QAction](Data/QAction.csv) with `lake exe QActionStudy | cmp - Research/Data/QAction.csv`.
