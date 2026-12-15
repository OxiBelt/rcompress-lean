# Which gaps break a continued decoder

## Channel law

The [RFC 9841 codec rules](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.3)
include reuse of an interrupted decoder. Under the laboratory's
[execution semantics](ContainerExecution.md), padding relays a
channel, a directory or footer requires a stopped channel and
clears it, and a fresh compression mode must close its predecessor.
Use these precise rules when porting the theorem.

[ChannelCuts](../RCompress/Formats/Container/ChannelCuts.lean) tests the first nonpadding item of the suffix. If it uses
the keep mode, clearing the predecessor makes decoding impossible.
Otherwise clearing a stopped predecessor is unobservable at the
next fresh item or finalization. An unfinished predecessor would
already have failed there. Thus adding a directory and final
footer either forces failure at a marked gap or preserves the
original final outcome. `cuts` includes initially invalid inputs.
`transferred` combines the law with consistent relabeling.

This test is about the codec channel. It does not by itself
guarantee legality of splitting a metadata association or updating
an absolute reference. A single backwards Boolean scan can mark
every gap by carrying the next nonpadding keep decision. The
leading gap, trailing gap and empty suffix follow the same rule.

## Evidence

[NKeepStudy](../NKeepStudy.lean) intervenes in parsed executions using placeholder metadata.
It isolates execution from layout and compares both original and
relabeled runs. Seven families and four credits give 136 decisions
with 52 barriers, 20 of which are invisible to a test of only the
immediately following item. The many-part example at credit 512
retains two of seven gaps. Reproduce [NKeep](Data/NKeep.csv) with `lake exe NKeepStudy | cmp - Research/Data/NKeep.csv`. For
wire-level code, run the layout and position tests as well.
