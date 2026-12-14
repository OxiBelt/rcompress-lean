# A window pass that omits literal decoding

## Contract

Input is the parsed block list of a **validated** source, its initial
tracks and initial frame position. Output describes all windows and
seed lengths consistent with the fixed block boundaries and the
original regenerated output. We keep parsed entropy state and require
the needed seed suffix to agree when transferring output. This is
useful for re-advertising already checked archives or for inspecting
output of a known encoder. It does not validate an input.

[BlockNeed](../RCompress/Formats/Zstd/BlockNeed.lean) erases the
literal book. For a coded block read the literal header, skip
`packed` bytes including any book, take `size` as pool length and
read only the sequence section. Retain repeat slots and previous
sequence tables across boundaries. Raw and RLE preserve these.
Process [sequence demand](ZstdNeed.md) and join its three coordinates
with the regenerated block size in both window coordinates.
[ChainNeed](../RCompress/Formats/Zstd/ChainNeed.lean) proves that
this computation follows the actual track updates. A tail loop
and an independent recursive composition give identical results,
including on errors.

[WireNeed](../RCompress/Formats/Zstd/WireNeed.lean) also joins
`max(Block_Size,payload_length)`. Charge one payload byte even
for RLE size zero. Include both the compressed and regenerated
constraints in
[RFC 8878 §3.1.1.2](https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.2).
The fixed 128 KiB limit was already checked on the source. The
target width test is necessary and sufficient to retain the same
block wire. The main result `Projection.source` constructs the
summary for every valid source. `iff_move` proves exact acceptance
under any target context agreeing on the required dictionary
suffix. It preserves every output byte and the final tracks,
including the erased Huffman book. The two-rule difference remains
at most one. Arbitrary smaller outer or replay bounds are ruled out
by replaying the analysis on a hypothetical target.

[NeedExamples](../RCompress/Formats/Zstd/NeedExamples.lean)
rules out an unconditional validator. A terminal compressed block
with payload `03 00 00 00` has a treeless section and no previous
tree. Erasure succeeds and the full block relation has no output.
Do not use a positive result as a certificate of validity. Even a
well-formed header and payload length do not remove that obligation.

## Cost and implementation

Price by block headers, sequence section decoding, per-command
summary updates and skipped payload bytes. With B blocks and S
commands there are B outer updates, at most B peeks of at most
five literal-header bytes each and S geometry updates on successful
inputs. Add the existing cost of reading sequence sections including
FSE table updates. No regenerating literals, copying matches,
maintaining a history ring or hashing output is required in this
pass. The Lean prototype holds the parsed list, uses a linked-list
drop to traverse skipped bytes and materializes the sequence list
for each block. A future implementation can advance an indexed
cursor by checked header and payload lengths. Keep the fixed
summary, sequence tables and current section work space. Retaining
the source for a second pass, validating it, and handling checksum
or dictionary changes have separate costs.

## Evidence and limitations

Run `lake exe ZProjectionStudy` for the
[boundary examples](Data/ZProjection.csv). Two equal RLE blocks
followed by a three-byte direct match at distance 8192 require
windows (8193,8192). Move the start back by one into a 27-byte
dictionary and only its last byte is needed. The pair becomes
(8192,8193). A literal-only example needs three bytes for its
compressed block even though it emits one.

For the [per-input measurements](Data/ZProjectionCorpus.csv)
use the [Canterbury fixtures](Corpus.md), the group-priced Lean
outputs with 4096-byte cuts and depth 16, and the
[dictionary fixtures](ZstdDecoder.md). From the repository root
run the following after building the executable.

```bash
export LC_ALL=C
.lake/build/bin/ZProjectionStudy .research-cache/corpus/*.bin \
  .research-cache/corpus/fixture.dict
```

Each run checks the original output, both computed window minima
with a clipped seed, failure one byte below each positive minimum
and failure with a one-byte-short seed whenever applicable.
The oracle rechecks block extents and uses the verified split replay
and checksum path. It supplies a semantic header directly. These
numbers are **before** rounding to a representable header.

* Of 44 external frames across levels 1, 3, 9 and 19, 21
  had lower RFC-text floors than the original window. The window
  sums across independent frames went from 10,737,680 to 8,746,358
  bytes. This sum measures potential allocation across frame
  openings. Peak memory depends on concurrency and implementation.
* The external frames comprise 133 blocks, 1,005,702 sequences
  and 1,218,556 regenerated literals. Skipping 812,652 packed
  bytes avoided decoding 124 fresh and nine reused literal sections.
  Sequence reading remains substantial.
* All eleven Lean encodings admitted smaller windows. The floors
  sum to 44,681 versus 1,441,792 bytes initially. The block-local
  parse gives up cross-block matches. Compare encoded sizes in
  the recorded rows before selecting this workload trade.
* A formatted dictionary example needs 1,877 of 1,879 content
  bytes, including a block using the dictionary book. A raw example
  needs all 2,048. The savings from dictionary clipping here are small.

No result promises a smaller encoding, hardware throughput or
HTTP compliance. Header synthesis and the HTTP policy must also
succeed before changing declarations.
