# Validating and retaining concatenated Zstandard frames

## Interface

`Retarget.Archive.prepare p g k xs` takes a source policy, target
goal, total output credit and byte input. The result contains every
skippable frame in full, and a header plan with the exact original
suffix for each standard frame. No header choice has yet been made.
Plans are useful even if a later recipient cap is infeasible.
See [RFC 8878 §3.1](https://www.rfc-editor.org/rfc/rfc8878#section-3.1).

[SeriesPiece](../RCompress/Formats/Zstd/SeriesPiece.lean)
validates each standard frame with the [adaptive path](ZstdDispatch.md)
and leaves skippable metadata untouched. Accumulated output credit
alone crosses frame boundaries. Entropy tables, repeat offsets,
window history and the checksum start from the newly selected
frame and dictionary state. The target profile is independent of
the source window policy.

[WholeSeries](../RCompress/Formats/Zstd/WholeSeries.lean)
proves soundness and completeness of a tail-recursive collector.
There are at most `floor(input_bytes/8)` frame iterations.
[CollectExact](../RCompress/Formats/Zstd/CollectExact.lean)
proves the result exists iff the full decoder succeeds under
the same policy and budget. The sum of reported counts equals
the decoded length and the sum of retained wire lengths does
not exceed input length. Empty outer input fails. A series of
only skippable frames can succeed with zero output.

## Avoid rescanning the length of the rest

The reference frame reader computes the length of the unread
linked-list suffix to budget its block loop. Repeating this at
each boundary can dominate short frames. [FrameFuel](../RCompress/Formats/Zstd/FrameFuel.lean)
proves the initial byte count is always a sufficient upper bound
for this call. A last-block marker ends the loop at the same
position with any such overestimate. Retention uses the known
physical sizes of each frame's blocks and checksum or its
skippable payload length. The model peeks at most the variable
header again to obtain the byte tail. Each body is traversed
for its own range. An indexed port can instead retain offsets
and lengths into an immutable owner.

[SeriesFuel](../RCompress/Cost/SeriesFuel.lean) uses m empty raw
frames, each of length nine. The internal length scans alone
visit `(9m²−3m)/2` nodes. One initial length pass visits 9m.
Even ignoring the common outer scan, the repeated count exceeds
that amount for m≥3. This is a linked-list cost. A caller that
already has a constant-time length field will not see this
particular reduction. The retained lists, parsing work and
entropy allocations are still separate.

## Reproduction

Run `lake exe ZPiecesStudy` for the [prefix and budget
grid](Data/ZPiecesCases.txt). Including skippable tags, raw and
checksummed frames and a byte replacement, 23,616 queries
agreed with split replay. At 2,048 empty frames the original
internal length bill reaches 18,871,296 nodes on an 18,432-byte
input.

For [workload series](Data/ZPiecesCorpus.csv) run
`.lake/build/bin/ZPiecesStudy .research-cache/corpus/*.bin`
in a C-locale shell. The five encoding modes each supply
eleven standard frames interleaved with eleven skippable frames,
including 495 bytes of skippable wire. Each decodes to 2,810,784
bytes. The harness checks each retained range against independent
frame splitting and rejects a budget short by one. These are
the same [checked single-frame fixtures](ZstdRetarget.md) used
for header selection.
