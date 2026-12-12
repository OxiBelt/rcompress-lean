# Handoff · Zstandard literal sections

## Verified interfaces

The namespaces are `RCompress.Zstd.Huffman` and
`RCompress.Zstd.Literals`. The models follow
[RFC 8878 §§3.1.1.3.1 and 4.2](https://www.rfc-editor.org/rfc/rfc8878.html)
and the four-stream lower limits in
[verified erratum 7297](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html).

- `finish_iff` derives the last weight from the gap to the next power
  of two. Require that the gap is itself a power of two, depth is at
  most 11, no weight exceeds it, and a weight-one symbol exists.
  `Complete.capacity` proves full Kraft capacity and a maximum
  alphabet of 256. The reader uses the verified longer-first
  [canonical codebook](PrefixCodes.md).
- `weights_iff` covers both raw upper-nibble-first weights and an
  independently delimited two-state FSE payload. Each direct header
  specifies 1 through 128 explicit weights. The last unused nibble is
  ignored. `direct_spec` proves the corresponding emitter.
- `duo_iff` recognizes the alternating FSE states with accuracy at
  most six enforced by the surrounding distribution parser. When
  the next update has insufficient bits, the two current symbols
  finish the stream. The number of decoded values is capped at 255.
  In particular, exhaustion alone does not stop a zero-bit transition.
  `dual_exists` shows how to choose terminal states for a supported
  list of at least two symbols. Pick the lowest state for the first
  terminal symbol. It needs a positive-width update, so an empty
  remainder genuinely terminates. `compressed_spec` also requires
  the representation to fit the one-byte compressed-length convention.
- `stream_exact`, `four_exact`, `stream_roundtrip` and
  `four_roundtrip` establish one- and four-stream semantics including
  reverse padding, exact consumption, jump sizes and regenerated
  lengths. For n ≥ 6, the first three lengths are ⌈n/4⌉ each.
  `chunk_bounds` proves the residual fits and does not underflow.
  Check the declared packed size separately. The fourth lane can have
  zero symbols and still needs a physical end marker.
- `Literals.header_iff` parses at most the first five bytes of the
  literal section to determine its header. `exact_read` characterizes
  the entire section, its output limit, the retained tree and the exact
  suffix. `store_spec`, `fresh_spec` and `reuse_spec` connect writers
  to the same format relation. Only a fresh compressed tree replaces
  the prior Huffman tree.

## Independent observations

The worked example in RFC 8878 table 26 orders the last two symbols
differently from table 25. Following the canonical construction and
table 25, bytes `10 0d` decode to 0,1,5,4. The stated 0,1,4,5 is
represented by `01 0d`. `Experiments.Weights.example_order` proves
both values. The external Zstandard 1.5.7 decoder returned the same
two byte sequences for frames with raw literal tree `84 43 20 10`.
This is an interpretation note, not an assertion of a new verified
erratum.

For the sparse alphabet with only bytes 97 and 98 present, both have
weight one. The 98 explicit weights are 97 zeros then a one. The
direct description occupies 50 bytes. With log 5 and normalized
counts [31,1], the compressed description occupies five bytes,
`04 e0 0f 81 51`. The theorems `direct_size` and `compact`
establish the counts and exact compressed encoding. Table search,
construction and decode work are extra. This choice is specific to a
very sparse alphabet and does not give a universal size improvement.

```bash
set -euo pipefail
lake build Vectors
for form in direct fse; do
  for streams in one four; do
    .lake/build/bin/Vectors weights "$form" "$streams" < /dev/null |
      zstd -qdc | cmp - <(printf ababbaab)
  done
done
```

All four outputs matched. `lake test` separately checks tree reuse,
zero-byte truncation through the final byte, insufficient output,
bad sizes, multiple valid header widths, and invalid weights.

## Implementation implications

The four independent streams can be decoded in lanes. Preserve each
lane's logical bit boundary and require exact final consumption. The
reference materializes the reversed bits and traverses one trie per
symbol. Its symbol traversal bound is 11 bit tests, with additional
costs for tree construction and reversal. Future layout selection can
reuse the proved table planner. Account for jump setup and short-input
fallback. Avoid counting the tree twice in a reused block, and keep
the FSE weight states separate from the sequence states.
