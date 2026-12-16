# No frame loss through 38 bytes

## When a simpler solver is sufficient

Take any complete answer to the bit-and-issue problem,
re-evaluate it via [the escape rule](ZstdIssueRegret.md)
and prune again. Under a zero byte allowance, every feasible
competitor has a covering representative. Since every
representative is feasible, pruning yields exactly the
minimal pairs. The [synchronized header bound](ZstdHeaderEnvelope.md)
vanishes through 38 bytes.

[FrameRegret](../RCompress/Formats/Zstd/Joint/FrameRegret.lean) transfers the guarantee to the six-byte envelope.
The result is independent of tie handling and holds at all
positive issue widths, with the same allowed history and
full coverage of that domain. Above the cutoff the additive
bound still holds without an increase in required issues.

## Controls

[ZEscapeLossStudy](../ZEscapeLossStudy.lean) checks every binary input through eight bytes and
adds structured inputs through 38 bytes, at widths four
and eight. The two price sets agree on all 1,108 requests
and 1,111 efficient prices. Three requests expose more
than one efficient pair. Reproduce [ZEscapeLoss](Data/ZEscapeLoss.csv) with `lake exe ZEscapeLossStudy | cmp - Research/Data/ZEscapeLoss.csv`.

This does not price dynamic or repeated tables or allow
cross-block references. Under the specified menu a future
system could use the bit solver for such short inputs if
its measured work justifies the dispatch.
