# Delivering chunk series without an intermediate list

The [single-chunk scanner](ContainerChunkFeed.md)
returns a value and an unused suffix. A series
consumer must immediately restart on that suffix.
Waiting for another packet or discarding the suffix
would make the result depend on the input split.

[ChunkFold](../RCompress/Formats/Container/ChunkFold.lean) distinguishes boundary and in-flight states.
At a boundary, an empty final input is a valid
empty series. At an incomplete word, finalization
fails. Completing a word calls the supplied handler
once, then continues from the next boundary.
The formal model allows the handler to fail.

## Refinement

The generic result relates scanner delivery to an
independent grammar sequence, an admissibility
predicate on every member and a left fold over
the parsed words. Its progress premise excludes
an empty production. A successful read therefore
strictly shortens the input. The located chunk
specialization advances by the actual encoded
size, including any redundant length bytes.
The final cursor equals the supplied base plus
the number of input bytes. Packet regrouping
preserves this result.

This removes the need for a temporary list of
all chunks when the downstream operation is a
fold. Live memory still includes the current chunk,
consumer state and any data retained by the
handler. An accumulating handler can use linear
storage. Successful calls to a handler before a
later failure are internal state changes. Avoid
irreversible publication before final validation.

## Replay

[ORepeatStudy](../ORepeatStudy.lean) compares streaming calls with a separate
whole-series parse and located fold. It tests empty,
repeated, incomplete, malformed and shifted inputs
under five combinations of base, cap and maximum
accepted offset. It tries one-byte packets and all
two-part cuts with empty packets interleaved.
The 14 successful combinations deliver 232 chunks.
Across both successful and failing combinations
all 4,640 checks agree.

Replay [ORepeat](Data/ORepeat.csv) with `lake exe ORepeatStudy | cmp - Research/Data/ORepeat.csv`.
