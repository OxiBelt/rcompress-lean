# Bounded round trips for the admitted frontier

## The exact envelope

Use the existing six-byte frame header with window 131,072,
no dictionary, no declared content size and no checksum.
Set the final bit on one selected block. [FrameSearch](../RCompress/Formats/Zstd/Joint/FrameSearch.lean) proves the
frame syntax, decoding semantics, agreement with the direct
execution witness and an input-length-plus-nine byte bound.
The established [HTTP window predicate](../RCompress/Formats/Zstd/Header.lean)
includes this header under [RFC 9659](https://www.rfc-editor.org/rfc/rfc9659.html#section-2).

For any allowed output bound the independent decoder returns
the whole input under either window rule. A smaller budget
cannot return a different shorter byte string. Determinism
at the true length contradicts such an output. The exact
[block frontier](ZstdAdmittedFrontier.md) transports through
the six-byte additive shift when the search is complete.

## Workload controls

[ZFrameStudy](../ZFrameStudy.lean) generates nine raw, three repeated and eighteen
compressed results. All 60 window-rule checks agree. The
54 nonempty short-budget cases return no result. At width
eight on 48 bytes the two efficient prices are 23 frame
bytes with six issues and 19 bytes with seven.
Reproduce [ZFrame](Data/ZFrame.csv) with `lake exe ZFrameStudy | cmp - Research/Data/ZFrame.csv`.

The frame envelope is deliberately fixed to isolate the
parse comparison. It cannot establish optimality under
dynamic tables, repeat choices, alternative headers or
different segmentation. The decoder issue count does not
include entropy parsing or validation.
