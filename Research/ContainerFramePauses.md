# Observe a boundary before final approval

A complete chunk can be followed by more bytes in the next
packet. In particular the consumer may still require another
resource fragment, directory records or a footer. A successful
pause cannot serve as evidence that a caller can commit output.

[FramePauses](../RCompress/Formats/Container/FramePauses.lean)
creates a diagnostic projection of the consumer. Its step
operations are unchanged. Instead of applying the original
closing function, it returns the private state and cursor
at an actual chunk boundary. No such projection succeeds
mid-header or mid-chunk.

The theorem `boundary_packets` states both directions.
The input prefix must have a grammatical frame witness.
Every body must be admitted. Initialization with the original
flags and left-to-right delivery must yield the reported
state. The reported cursor equals the length of the prefix.
Conversely, these conditions imply the actual machine is
paused there. `commit` proves that explicit end of input
at that point still applies the original consumer's close.
A checked example reaches the boundary after the signature
and a zero flag, then fails layout close for every profile.

## Experiment

[LPauseStudy](../LPauseStudy.lean) varies the received
prefix at every byte, splits it in two with an empty packet
in between, and checks that boundary snapshots of the
collecting sink agree with independent frame parsing. The
1,660 prefixes contained 240 incomplete signatures or
missing flags, 1,224 in-progress chunks and 196 boundaries.
Only 46 of all prefixes passed layout inspection. Replay
[the table](Data/LPause.csv) with
`lake exe LPauseStudy | cmp - Research/Data/LPause.csv`.

In a later port keep a distinct close operation and a
private pause handle. Recording a boundary cursor is
constant extra work in the abstract state model. Copying
the private resource state can be expensive. The proof
does not require or price serialization of that state.
