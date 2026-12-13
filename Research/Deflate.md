# Handoff · Raw DEFLATE streams

## Verification chain

`RCompress.Deflate.Stream` relates the tree policy, advertised history
limit, initial dictionary, output and consumed bytes. Its independent
`StreamBits` relation threads the full history and absolute bit position.
Each block starts with one final flag and a two-bit type. No production
accepts the reserved type. At least three bits are consumed by every
block even when output is empty. This gives a termination bound of
⌊input bits / 3⌋ block iterations. Within a compressed block each token
other than the end marker must consume positive output credit.

- `Stored.read_iff` takes exactly the unused alignment bits at the
  current position, checks the two complementary 16-bit fields and
  requires every indicated payload byte.
- `Fused.reference_eq` proves the item-at-a-time interpreter equals the
  list-of-tokens reference at the full 32 KiB window. `Fused.read_iff`
  covers smaller windows. Literals and indexed, overlapping copies
  feed one local array. The decoder guards credit before the copy.
- `block_trim` justifies retaining only a suffix of the previous output.
  No block boundary clears the history. The [fixed](Fixed.md) and
  [dynamic](Dynamic.md) studies give the code semantics and tree policies.
- `stream_iff` characterizes success and the exact unused byte suffix,
  even when the final compressed block ends within a byte. `inflate_iff`
  specializes to a complete-tree stream, no preset bytes, full window
  and no trailing bytes. The suffix reader is used for wrappers.
- `store_bits` proves correct splitting at 65,535 bytes, including a
  single empty final block for empty input. `store_size` proves the
  complete size n + 5 max(1,⌈n/65535⌉). Given any valid parse,
  `selected_roundtrip` certifies selection by complete byte count among
  stored, fixed and dense dynamic candidates. `selected_bound` transfers
  the stored expansion bound to this choice.

These results cover [RFC 1951](https://www.rfc-editor.org/rfc/rfc1951.html)
under the explicit tree and length-284 policies. Do not equate the
complete-tree and broader canonical interpretations. The encoder
uses bounded-width integer fields and stops at the first end marker.
The evaluator materializes the input bit list, one block's produced
bytes, and whole returned output. Its position and fuel calculations
traverse lists. It does not yet prove a constant-space transport parser
or a global optimization over all block partitions. The [cut solver](BlockCuts.md)
optimizes a specified finite graph of mixed block choices.

## Checks

`Experiments.MixedBlocks.legal` and `readback` cover one fixed block
emitting AB, a stored block emitting CD and a final dynamic block
copying eight bytes at distance four. All three ignored alignment
bits before the stored length are set. The cross-block copy is invalid
at window three and valid at four. GNU gzip 1.14 accepted the
`Vectors mixed-blocks` output with the header and trailer for
ABCDABCDABCD. `lake test` includes every byte truncation of this vector,
a trailing suffix, missing end flag, malformed stored counts and raw
sizes from zero through 131,071.

All 33 [full Canterbury raw payloads](Corpus.md) decoded byte-for-byte.
The 1,029,744-byte spreadsheet also passed stored encode and decode.
For independent follow-up implementations, carry one bit-position
residue through stored blocks, use a cursor for the exact unconsumed
suffix and preserve the validated distance and credit checks when
replacing arrays with a ring or a caller-owned output slab.
