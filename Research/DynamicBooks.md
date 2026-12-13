# Data-trained dynamic DEFLATE, gzip and zlib

This layer takes a fixed legal LZ path and trains both canonical
codebooks. It then writes the full dynamic header and compares complete
byte streams. It is independent of the parser. The experiments use
literal-only, nearest-longest and fixed-price shortest paths on the
same inputs.

## Active symbols and optimality

[Prefix.Sparse](../RCompress/Prefix/Sparse.lean) removes zero frequencies,
solves the [length-limited problem](PackageMerge.md) on the positive
support and restores zero widths at omitted symbols. The empty
alphabet has no active code. A single active symbol gets a one-bit
code. Both cases have separate proofs. With two or more active
symbols the result occupies the full tree.

Given any competitor covering all observed symbols, project its
lengths onto this support. The projected widths are a subsequence
of the competitor, so the used capacity cannot grow. Its weighted
cost is unchanged, including when the competitor has a shorter list
with unused trailing indices. This proves `sparse_min` against all
applicable depth-bounded books, even those with additional active
symbols. Zero-bit singleton conventions elsewhere need their own
rules.

[Histogram](../RCompress/Prefix/Histogram.lean) relates an array fold
to independent event counts. `histogram_price` turns an exact dot
product into the sum of widths in original event order. No independence
assumption about the input events is needed.

[Events](../RCompress/Formats/Deflate/Events.lean) defines one LL event
for each literal or length, one end marker, and one distance event per
copy. `body_price` splits the exact body bit count into the two event
bills plus extra fields independent of the books. [Trained.minimum](../RCompress/Formats/Deflate/Trained.lean)
minimizes those bits over every dynamic book pair accepting this path.
The encoder transmits counts through the highest needed symbol,
respecting the lower bounds 257 and 1 and the nonreserved caps 286
and 30. A block with no copies transmits a single zero distance width.
The end marker is mandatory even on empty input. Code 16 can still
cross the LL/distance boundary as in the [header proof](Dynamic.md).

**Scope.** This is an exact minimum for the body at a fixed parse
under the 15-bit cap. It does not imply a minimum for the header,
the whole block, other token choices or other block boundaries. The
fixed-price path optimizes a different objective. Using it as the seed
remains an experimental choice.

## Pipeline and bounds

1. Take a valid token path with any allowed preset history. Count
   symbols, compute transmitted extents, train, then construct the
   canonical tables in numeric symbol order.
2. Use the existing [three-tree header optimizer](Dynamic.md). The
   baseline's code-length descriptions have 19 fields. Retain
   fallback to a direct legal description. No incomplete code is
   inserted to favor a shorter header.
3. [TrainedFields](../RCompress/Formats/Deflate/TrainedFields.lean)
   precomputes 286 LL and 30 distance reservoirs. Arithmetic symbol
   selection and concatenation produce the exact token bits. A copy
   uses at most 15 + 5 + 15 + 13 = 48 bits. Reuse the
   [bounded writer](BoundedWriter.md) with at least 55 bits of
   capacity to handle the seven possible residual bits. The executable
   uses 64. [TrainedWriter](../RCompress/Formats/Deflate/TrainedWriter.lean)
   proves stream equivalence for a single block and an append
   invariant for existing writer state. Count all header and end bits.
4. [TrainedFrames](../RCompress/Formats/Deflate/TrainedFrames.lean)
   considers a sequence of stored blocks, one fixed block and one
   trained dynamic block. It eagerly emits the dynamic trial, computes
   the exact two fallback sizes, and materializes at most one fallback.
   Stored wins ties, then fixed, then dynamic. `pick_spec` proves
   exact minimum size in this menu. At a given depth and bucket count,
   `baseline` also proves the shortest-path selector is no larger than
   the existing greedy fixed/stored selector. Gzip uses the default
   member header. Zlib uses level field two and supports a preset
   dictionary. Both have unconditional round trips with sufficient
   output credit and, for zlib, the matching preset.

For T tokens and C copies the two histograms process T + 1 and C
events. The reference computes multiple list projections and retains
the tokens. The arrays have at most 316 frequency slots in total.
The two price-sorted reconstruction masks reserve at most 900 + 100
bytes together, excluding the active rows, lists, input, output and
sort workspace. The emission tables hold 316 logical reservoir entries.
Their simple initializer recomputes canonical numerals; assembly
should charge this setup separately. Body emission makes T + 1
field pushes plus the block tag and dynamic header. The header
planner is bounded by the 318-width limit. Its simple enumeration
of 156 commands per row and tree remains expensive on small blocks.
Tree training needs the whole path or equivalent statistics before
emission. This prototype does not offer bounded startup delay for an
unbounded single block.

## Results

[Dynamic.csv](Data/Dynamic.csv) records seven plans per file.
`hlit` and `hdist` are the actual transmitted counts before subtracting
257 and 1. `header` excludes the three tag bits. `ll_bits` includes
the end marker. `dense_body` is the bit cost for the same path under
the earlier near-uniform book. Each complete stream includes padding.

The per-file frontiers minimize bytes, indexed search charges, summed
package mask bytes, direct replay waves at width 16 and maximum logical
distance. Search counts chain visits and guarded comparisons, plus
literal and copy offers in dynamic programming. Symbols labeled
`dp` use fixed prices in the match solver, then either fixed or trained
entropy codes. Stored data use ceiling(N/16) bulk waves. Literal tokens
cost one wave each. These coordinates exclude setup outside the two
mask buffers, bit parsing, table construction, header search and
wrapper checksums. They compare these plans under the stated
abstraction only.

At 65,536 slots and depth 16 the aggregate sizes are 891,524 bytes
for fixed-price paths in fixed blocks and 706,786 for the identical
paths with trained entropy coding. Greedy dynamic costs 804,223 and
literal-only dynamic costs 1,313,254. On alice29.txt, dynamic coding
of the fixed-price path takes 54,469 bytes versus 57,931 with greedy.
The corresponding search charges are 5,842,576 and 811,709. All
11 inputs retained both plans. Three literal-only fixed choices fell
off their frontiers. The experiment establishes no native speedup.

The dynamic empty block has bytes
`05 e0 25 d9 b6 6d db b6 6d b7 ee 3f 0e 00`. It costs 14 bytes.
The fixed block costs two. This rejects a policy of always training
and transmitting a dynamic book. `lake test` checks 36,099 supported
code alternatives and covers all-zero, one-symbol, mixed, overlapping
and preset paths. Six small inputs across three token policies and 33
complete trained blocks passed Lean inflate and GNU gzip. An additional
11 complete streams of each wrapper type passed the Lean decoder and
the corresponding external decoder.

## Reproduce

Follow [Corpus](Corpus.md) and [BoundedWriter](BoundedWriter.md) to
prepare inputs and matching envelopes. Use the known 10-byte default
gzip headers and eight-byte trailers only for exactly the same source.

```bash
set -euo pipefail
lake build
lake test
.lake/build/bin/DynamicStudy .research-cache/corpus/*.bin > .research-cache/dynamic.csv
cmp .research-cache/dynamic.csv Research/Data/Dynamic.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
for f in *.bin; do
  for m in greedy dp literals; do
    raw="$f.dyn${m}16.raw"
    "$v" dynamic-learn "$m" 16 < "$f" > "$raw"
    "$v" inflate 1100000 < "$raw" | cmp - "$f"
    { head -c 10 "$f.index.gz"; cat "$raw"; tail -c 8 "$f.index.gz"; } |
      gzip -dc | cmp - "$f"
  done
  "$v" trained deflate 16 < "$f" | cmp - "$f.dyndp16.raw"
  "$v" trained gzip 16 < "$f" > "$f.trained.gzip"
  "$v" trained zlib 16 < "$f" > "$f.trained.zlib"
  "$v" gunzip 1100000 < "$f.trained.gzip" | cmp - "$f"
  "$v" unzlib 1100000 < "$f.trained.zlib" | cmp - "$f"
  gzip -dc < "$f.trained.gzip" | cmp - "$f"
  pigz -dc < "$f.trained.zlib" | cmp - "$f"
done
```
