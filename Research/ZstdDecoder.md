# Handoff · Composed Zstandard decoding

## Proof boundary

In `RCompress.Zstd`, `decode_iff` proves acceptance exactly when the
input is a nonempty series of frames with an output under the supplied
policy and cumulative output cap. `Stream` combines the independent
frame syntax, block and sequence relations, dictionary selection and
the checksum relation. The decoder can return `none` for either invalid
input or an exhausted resource policy. The [reporting packet reader](ZstdDiagnostics.md)
refines this observation with typed faults. `stream_join` proves closure under frame
concatenation. `roundtrip` proves inversion of the raw/RLE encoder.

- `part_iff` and `blocks_exact` compose compressed literals, entropy
  updates and repeat offsets. Plain blocks preserve all tracks. Newly
  compressed literal trees replace the previous book, and a zero-count
  sequence section preserves the previous tables. Regenerated sizes
  are checked against both the block maximum and remaining output credit.
  `Decoded.size` bounds output by the number of blocks times the block
  maximum. `Decoded.join` proves composition at block boundaries.
- `dictionary_iff` validates formatted dictionaries against
  [RFC 8878 §5](https://www.rfc-editor.org/rfc/rfc8878.html). Tables
  appear in the order Huffman, OF, ML, LL, followed by three little-endian
  repeat values. The RFC profile checks positive repeats less than the
  complete dictionary size. The inclusive upstream profile uses positive
  repeats no greater than content size. Referencing missing history fails
  in both profiles. `raw_dictionary_iff` checks the eight-byte minimum.
- A caller provides a resolver of already validated dictionaries.
  A missing entry for ID zero means no dictionary. It may supply a
  default at zero. An explicit nonzero ID must match the supplied
  dictionary. Public mode requires a caller-supplied registration fact
  for nonzero reserved IDs. This research uses private arrangements
  by default. Never infer registration from the existence of a file.
- `XXH.digest_iff` establishes agreement between a byte-at-a-time
  implementation of seed-zero XXH64 and its complete-stripe grouping.
  `XXH.feed_append` covers arbitrary splitting and `XXH.tail_bound`
  proves at most 31 residual bytes. Both descriptions share the
  arithmetic round and avalanche primitives from the
  [XXH64 specification](https://github.com/Cyan4973/xxHash/blob/dev/doc/xxhash_spec.md).
  The proof is about grouping and exact arithmetic in Lean's UInt64
  operations. The numerical constants are separately checked by vectors.
- `http` uses the [RFC 9659](https://www.rfc-editor.org/rfc/rfc9659.html)
  8 MiB window limit. Larger general windows can be admitted by a
  different policy. The cap does not limit the total permitted output
  of a many-block frame. The explicit output budget does that.

The model is a complete-frame evaluator with policy-qualified semantics.
It materializes input, parsed frame descriptors, bit lists and output.
The 31-byte checksum bound does not bound these other objects. A
resumable byte-by-byte transport parser and resource accounting for all
concrete objects are separate from these theorems. Consult the
[frame](ZstdFrames.md), [repeat](RepeatStates.md),
[literal](ZstdLiterals.md) and [sequence](SequenceWire.md) studies for
boundary choices, alphabet limits and interpretation notes.

## Experiments

Build `lake build Vectors`. The runner accepts `unzstd LIMIT` or
`unzstd-inclusive LIMIT`. For example, recheck reference vectors with
`zstd -q -3 -c input | .lake/build/bin/Vectors unzstd 1100000 | cmp - input`
under a shell with pipeline failure propagation. The non-Rust CLI is
used only as a source or validator of interoperability vectors.

Zstandard 1.5.7 produced matching low XXH64 words for all-zero inputs
of lengths 0, 1, 3, 4, 8, 16, 31, 32, 33, 64, 258 and 4096. The tests also
check every split of a 99-byte input and reject a changed checksum.
Both [offset witnesses](SequenceWire.md) and all four
[Huffman fixtures](ZstdLiterals.md) decode correctly through the composed
decoder.

The [Canterbury protocol](Corpus.md) covers 44 prefix vectors and
11 full-member vectors. Two additional dictionary fixtures passed.

```bash
# In .research-cache/corpus after preparing the .head files
zstd -q --train --maxdict=2048 --dictID=42839 -o fixture.dict *.head
zstd -q -3 -D fixture.dict -c alice29.txt.head > alice.dict.zst
../../.lake/build/bin/Vectors unzstd-dict formatted fixture.dict 2048 \
  < alice.dict.zst | cmp - alice29.txt.head
zstd -q -3 -D grammar.lsp.head -c grammar.lsp.bin > grammar.raw.zst
../../.lake/build/bin/Vectors unzstd-dict raw grammar.lsp.head 3721 \
  < grammar.raw.zst | cmp - grammar.lsp.bin
```

The formatted fixture had SHA-256
`10e7103ed41b28f18c59be6ad74bfe54ee848cf0525c3cca50458c026e8dce78`.
The trainer warned about a small training set. These fixtures test
parsing and reference access only. They supply no dictionary-quality or
compression-ratio evidence.
