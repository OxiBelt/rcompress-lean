# Packet composition and Zstandard event readers

## Contract

A [byte driver](../RCompress/Core/ByteDriver.lean) has a continuation
state and a positive-length scanner for each event. One event may
emit bytes and change the continuation. A fresh cursor is at the
boundary before an event. A pending cursor additionally stores the
scanner's suspended state. Only a fresh cursor satisfying the end
predicate accepts EOF.

The step proof factors a nonempty accepted input into the first
scanner event and the remaining computation, with the input suffix
and concatenated output preserved. Each completed event consumes at
least one byte. A scanner which accepts without input cannot be plugged
in as a top-level event. Zero-length nested fields are allowed.

[DriverPackets](../RCompress/Core/DriverPackets.lean) proves that the
tail-recursive packet loop agrees with the bytewise reference and
arbitrary partitioning, including empty packets, preserves its result.
There are two useful output interfaces.

* `packet` returns all the output produced while consuming one packet.
  Caller storage must account for its full size.
* `pull` stops at the first nonempty event, returning the untouched
  input suffix and next state. It consumes at least one byte of any
  nonempty successful input. An empty output consumes the entire
  packet. A per-event output bound transfers directly to a pull.
  A subsequent failure does not retract already delivered bytes.

[Promotion](../RCompress/Core/Promotion.lean) verifies option-valued
terminal conversions and embedding a smaller scanner in a disjoint
state space. [Pocket](../RCompress/Core/Pocket.lean) handles a bounded
length by counting down and prepending. No length scan is required
per byte. Only the final acceptance reverses the list. A field of
maximum length `n` has fewer than `n` pending bytes.

## Zstandard fields

[HeaderScan](../RCompress/Formats/Zstd/HeaderScan.lean) proves the
variable header matches the whole-list parser including dictionary
identifiers, the content-length adjustment and zero-width fields.
[OpeningScan](../RCompress/Formats/Zstd/OpeningScan.lean) dispatches the
standard magic or any of the sixteen skippable values, and proves
identity of the untouched suffix.
[BlockScan](../RCompress/Formats/Zstd/BlockScan.lean) parses the
three-byte block word, validates kind and both size limits, and
collects exactly the declared payload. RLE consumes one data byte.
A raw or compressed block has at most 131,071 pending payload bytes.
The completed block can have 131,072. Checksum parsing requires four
bytes. See [RFC 8878 §3.1](https://www.rfc-editor.org/rfc/rfc8878#section-3.1).

These are field readers and a generic event driver. The
[rolling block executor](ZstdSources.md) supplies history and replay.
The two proof layers do not by themselves establish the result for
a particular composition of state changes.

## Minimum state for skippable lengths and payloads

After the magic, a skippable frame supplies a little-endian 32-bit
length followed by that many ignored bytes. Demand an exact suffix,
including when another frame immediately follows. The
[countdown](../RCompress/Formats/Zstd/SkipCount.lean) discards the
decoded length once the counter is initialized. It can consume the
payload with no content storage.

| Pending portion | Count |
| --- | ---: |
| Length prefixes of 0, 1, 2 or 3 bytes | 1 + 256 + 65,536 + 16,777,216 |
| Payloads with 1 through 4,294,967,295 bytes still to skip | 4,294,967,295 |
| Total | **4,311,810,304** |

[SkipLower](../RCompress/Cost/SkipLower.lean) constructs and distinguishes
every pending state. Continue each prefix with a byte `x` followed by
enough zeros. For a partial size of `j` bytes encoding value `v`,
the number of additional bytes consumed equals

```text
(4-j) + v + 256^j * x
```

For a countdown the consumption is constant. The two tests `x=0`
and `x=1` therefore recover the phase and, if applicable, every
partial length byte. This is a symbolic argument. It never allocates a
four-gigabyte test vector. Every chosen prefix is incomplete and can
be completed. The residual lower bound applies to any deterministic
bytewise scanner returning unit and the exact input suffix. A 33-bit
checkpoint suffices. Any injective 32-bit pending-state encoding is
impossible. Completed, rejected and outer routing states are excluded.
A payload-only counter still fits in 32 bits.

## Validation and handoff

Run `lake test`. The [checks](../Checks/ByteDriver.lean) cover all
256 frame descriptors and splits through byte 18, every skippable
magic at seven lengths, truncated payloads, the full unsigned length
field, rank boundaries, a full-size block, reserved block types and
two arbitrary packet cuts including empty packets.

For a high-throughput implementation, use packet spans for the skip
countdown and fixed-field copies. Keep the partially received length
separate from the payload-only fast path. The executable Lean reader
uses one transition per byte. Jumping a whole input span is a separate
optimization requiring a corresponding prefix-equivalence proof.
When emitting incremental data, communicate that final integrity can
only be established at the end of the enclosing frame.
