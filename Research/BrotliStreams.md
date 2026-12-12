# Handoff · Complete Brotli streams and uniform blocks

The stream grammar follows [RFC 7932 §§9–10](https://www.rfc-editor.org/rfc/rfc7932.html#section-9)
with the rejection checks for reserved bits, nonminimal lengths and
nonzero fill enabled. The large-window escape requires explicit opt-in
under [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841.html#section-6).
All names below are in `RCompress.Brotli`.

## Wire contract

1. Read the window code. The ordinary endpoints are 10 and 24.
   Shared mode additionally permits the 14-bit escape with 10 through
   62. Subtract 16 after exponentiation. `window_read` and
   `window_valid` prove the two directions. Keep the large flag even
   when the represented window would fit the original range.
2. Read ISLAST and only then, if present, ISLASTEMPTY. An empty last
   block needs no other fields. For MNIBBLES = 0 check the reserved
   bit, skip-length width, high byte and zero alignment before skipping
   metadata. Metadata contributes no history or output.
3. Otherwise read MLEN minus one using 4, 5 or 6 nibbles, checking
   minimal width. A nonempty last data block has no ISUNCOMPRESSED bit.
   For a stored block check alignment and copy exactly MLEN bytes.
   For a compressed block transfer history into the
   [command engine](BrotliReplay.md) with exactly MLEN output credit.
   Reinitialize block categories and entropy tables. Retain output
   and recent distances across blocks.
4. Charge the full decoded block against the caller's budget. Require
   exactly the shortest final zero fill. Additional bytes, even zero,
   are outside the single-stream grammar.

`Payload`, `MetaBlock`, `Sequence` and `Stream` compose relations by
splitting finite bit words. They have no recursive parser fuel or
caller-selected output bound. `payload_iff`, `meta_iff`, `blocks_sound`
and `Sequence.read` connect the implementation to each level.
`MetaBlock.progress` counts at least a header bit even for skipped
and empty blocks. Hence the suffix length bounds the number of blocks.
`decode_iff` states exact acceptance iff the word has a stream
derivation with the given output and that output fits the cap. The
optional result conflates malformed input and exhausted credit. A future
incremental decoder needs distinct statuses and a retained bit cursor.

## Writer A · uncompressed data

Choose WBITS 16. At most 65,536 bytes fit the mandatory four-nibble
field. Put one non-final stored block per nonempty chunk, then the
two-bit last-empty block. The first header takes 21 bits including the
window. Each later one takes 20. Both round to three bytes. The final
marker occupies one byte even for empty input.

`store_spec` proves the bit-level writer for every byte string, context
table, dictionary source and extension mode. `putRaw_eq` proves a
refinement which packs only headers and appends the original octets.
It uses alignment modulo eight to eliminate the bit cursor at chunk
boundaries. `putRaw_size` proves exact size

```text
S(n) = n + 3 ceil(n / 65536) + 1.
```

Use `directStore` for vectors. A linear payload traversal plus one
constant-size header per chunk suffices in an implementation. The
functional list result still occupies linear space.

## Writer B · one repeated byte

The last insertion in a compressed block can fill the entire block.
Then the copy is omitted. Choose insert = n, copy = 2, explicit distance
mode. Use one block type for each category, zero direct and postfix
parameters, mode zero, and one literal and one distance tree. Transmit
three singleton books with the desired byte, the combined command tag
and distance symbol zero. Every emitted literal has code length zero.
The distance book is mandatory although it is never used.

`Uniform.triple_read` certifies this control sequence.
`Uniform.literal_read` proves the zero-bit insertion by induction even
as the context changes. `Uniform.last_insert` plugs that fact into the
independent command derivation. `Uniform.fill_roundtrip` holds for every
byte and every 1 ≤ n ≤ 2²⁴ within the caller's credit. The proof never
uses decode-and-compare as an acceptance test.

The window uses 1 bit, the last-block header 20 + 4e, the control
fields 13, and singleton books 12, 14 and 10. Here e counts extra
nibbles. With insert extra width w there are 70 + 4e + w bits before
padding. `Uniform.fill_size` and `Uniform.fill_bound` prove a total
of 9 through 13 bytes. The copy-length tail costs zero. No search or
literal payload is needed when n and the byte are already known.
Classifying an arbitrary list still takes a length pass and up to n−1
byte comparisons. The general command decoder visits every literal.

`Uniform.choose` chooses the strictly shorter candidate on a uniform
input of legal length, with stored output breaking ties. It uses S(n)
without materializing a rejected stored candidate. `choose_ok` and
`choose_roundtrip` prove the size envelope and losslessness for any
writer satisfying `Candidate`. A one-byte input disproves the rule
“always choose a singleton book”. Its stored representation occupies
five bytes and its compressed representation nine. The selector
optimizes only this narrow byte-size choice. Retain separate work and
latency comparisons for other workloads.

## Evidence and limits

See [the corpus protocol](Corpus.md#brotli) and `streamBrotliChecks`
in `Tests.lean`. The latter exercises window endpoints, strict padding,
length canonicality, skipped metadata, truncations, reference streams,
budget cuts, raw chunk boundaries and singleton size jumps. It includes
early rejection of a 16 MiB declared output under a smaller cap.

The first command-loop implementation kept the old history reachable
across the append to compute its prior size. In the generated Lean
representation this precluded unique ownership of the array. Merely
binding a size locally left a deferred read. `handoff` evaluates the
size before transferring the history across a non-inlined function
boundary. The same loop proofs still apply. Read the recent offsets
separately before a local copy. Recheck ownership after compiler changes.
The vector qualification recovered the four prior timeouts. No
instruction-level or hardware throughput conclusion follows.

Current bit lists materialize the input. The array retains all output,
and block position updates can traverse large remaining bit suffixes.
A stream with many small blocks can have quadratic traversal work.
This is a whole-stream proof with an output cap. Future work should
bound physical history, maintain a counted cursor, and fuse zero-bit
commands without changing cache transitions or error behavior.
