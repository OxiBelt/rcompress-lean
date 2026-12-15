# Packetized frame syntax with a reusable sink

A reader must distinguish the signature and flag
bytes from a [series of chunks](ContainerChunkFold.md).
[FrameFeed](../RCompress/Formats/Container/FrameFeed.lean) introduces a sink with an initialization
function of the flags, a partial operation on each
located chunk and a final operation receiving the
actual end offset.

While matching the signature retain the remaining
expected bytes. Reject a wrong signature or
unsupported version. Initialize the sink on the
flags byte and start chunk offsets at five.
The chunk driver preserves unfinished words across
packet boundaries. Only successful termination at
a word boundary calls the closing operation.

## Semantics and limits

`packet_eq` gives equality with parsing the flattened
file, checking per-chunk admission and operating
on the located frame. One specialization collects
the chunks and proves the ordinary frame round
trip for every segmentation of writable chunks
with the modeled version. Other sinks need not
retain that list.

The header state is bounded by a fixed signature.
After it, memory depends on the active chunk and
sink. Collection stores the whole frame. A port
intended to stream can instead connect a validator
or extraction fold. Keep syntactic success separate
from order, closing rules and decoded archive
validity. A syntactically shorter file can end
at a chunk boundary without satisfying those
additional conditions.

## Checks

[OFrameStudy](../OFrameStudy.lean) varies all 256 flag bytes, changes the
signature, truncates a representative encoding
and tests multi-chunk examples. Sixty-four flag
bytes pass the version condition. No signature
change is accepted. Of 197 truncation cases, 12
are syntactically complete. Altogether 82 of
467 strings parse. The study checks 23,390
packet lists including one-byte inputs, empty
intermediate packets and varying sink limits.

Replay [OFrame](Data/OFrame.csv) with `lake exe OFrameStudy | cmp - Research/Data/OFrame.csv`.
