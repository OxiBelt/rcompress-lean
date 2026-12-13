# Position-aware DEFLATE block selection

The [single-block writer](Reprice.md) exposes two risks to a block
optimizer. A cut changes the available match lengths and the header
trained on that parse. A stored block also depends on the bit position
at entry. This study compares complete reparses at selected boundaries
and solves the resulting finite partition problem exactly.

## One label per cut

For a fixed candidate block with uncompressed length n, its end
position F(x) in the bitstream is one of the following.

* Fixed or dynamic coding gives x plus the exact unpadded block cost,
  including three flags, header if present, extra fields and end code.
* Stored data gives x + 3 + pad(x+3) + 32 + 8n. The padding is the
  least nonnegative amount that reaches a byte boundary. A single
  such block requires n ≤ 65,535.

Both maps are nondecreasing, and advancing the start by a whole
number of bytes advances the end by that many bytes. The stored
case can collapse different starts to exactly the same end. The
[block proof](../RCompress/Formats/Deflate/Piece.lean) allows this
equality. Given two paths producing the same uncompressed prefix,
the shorter absolute bit position can never finish a common
continuation later. Their histories agree because block boundaries
do not reset the LZ window. No separate eight-phase table is needed.

[CutGraph](../RCompress/Spec/CutGraph.lean) defines paths by the
available edges independently of the dynamic program. Its exhaustive
enumerator is sound and complete at fuel equal to the endpoint
index. [CutTable](../RCompress/Algorithms/CutTable.lean) keeps one
minimum label and a reverse path at each cut. To add a cut, extend
each permitted predecessor's best label by each block offered on
that edge. Monotonicity permits substitution of the best prefix
for any prefix in a competing path. The result is optimal at every
endpoint. This formulation requires only monotonicity of F, not
an additive price. Stable choice keeps the first occurrence of a
minimum. The proof does not optimize all secondary objectives on
ties.

## A strict failure of independent byte rounding

The [phase witness](../RCompress/Experiments/PhaseTrap.lean) uses 42
distinct bytes 144 through 185, split 4, 31 and 7. The outer blocks
use fixed literals and occupy 46 and 73 bits. The middle as fixed
literals occupies 289 bits, or 37 bytes alone. Stored it occupies
36 bytes alone. Starting at bit 46 changes the stored padding. That
choice finishes the entire stream at bit 409, requiring 52 bytes.
The fixed middle finishes at bit 408 and fits in 51. Lean proves
both path lengths and their legality. GNU gzip decoded both.

## Candidate and wire contracts

[CutGrid](../RCompress/Algorithms/CutGrid.lean) divides the bytes into
nominally equal pieces, clamping the last cut. There is at least one
piece even for empty input. Width and span zero are both clamped to
one. At cut j consider up to span preceding starts, oldest first,
plus the origin at the last cut if otherwise absent. Each segment
gets an indexed slice of at most 32,768 preceding bytes including
the preset. The proof restores the full original history in the
block specification.

[BlockGraph](../RCompress/Formats/Deflate/BlockGraph.lean) proves
soundness for any nonempty certified factory. The two experimental
[builders](../RCompress/Formats/Deflate/BlockChoices.lean) supply

* stored data if a single length field is sufficient,
* a fixed block whose parse is greedy or fixed-price optimal within
  the given index depth,
* a trained dynamic block using the same greedy path or applying a
  guided strict reparse to the fixed-price optimum.

For each edge, order the alternatives stored, fixed and dynamic.
After selection also compare the independent multi-block stored
fallback, preferring it on a byte tie. This preserves its worst-case
expansion bound. The direct origin edge gives a proof of no regression
in bytes relative to the learned single-block selector with the same
parameters and trimmed preset. Increasing span at fixed width cannot
increase size. Changing width and span together need not preserve
the old edge set. There is no optimality claim over cuts outside
the grid, all possible data trees or unexamined matches.

[PieceWriter](../RCompress/Formats/Deflate/PieceWriter.lean) retains a
64-bit pending field bound. For a stored block, append its phase-aware
header, drain to zero pending bits and append payload bytes directly.
For a compressed block, reuse the proved token writers. [Assembly](../RCompress/Formats/Deflate/Assembly.lean)
sets the final flag only on the last piece, proves the stream relation
over the concatenated output and shows that the bit label predicts
the exact padded byte count. Complete round trips also cover gzip
and preset-aware zlib. The current optimizer waits for the whole
input and reconstructs a path. This is an offline encoder.

## Measurements and cost

For C cuts after the origin and positive span D there are at most
C(D+1) start/end pairs and at most 3C(D+1) candidate prices. See
[SplitCost](../RCompress/Cost/SplitCost.lean). The label transition
count excludes generating the proposals. The dynamic program has
C+1 cells, with persistent reverse lists sharing preceding labels.
This count excludes the sizes of retained block payloads and
transient candidate lists. The implementation constructs a fresh
hash index per start/end pair. In the worst case, a bounded edge
visits up to 32,768 history bytes plus D times the tile width.
The direct edge can span the entire input. At each endpoint the
reference implementation temporarily holds the incoming proposals
together.

[BlockStudy](../BlockStudy.lean) runs at depth 16 and 65,536 slots
with one strict step for the learned builder. [Canterbury results](Data/Blocks.csv)
give separate frontiers per member in padded bytes, selected block
count, indexed positions, parser row ceiling and payload/header fits.
The greedy parser visits at most the number of target bytes. The
strict builder runs two full backward tables per pair, including
history rows. A fit means training the pair of data trees and
generating a header with the single-seed refit policy. The model
does not count individual package-merge or prefix operations.
Trace letters s, f and d mark stored, fixed and dynamic blocks
followed by uncompressed lengths. When the stored fallback wins,
plan_bits still records the optimal grid price before fallback.

| Tile bytes | Span | Greedy output | Strict output | Indexed positions per builder |
|---:|---:|---:|---:|---:|
| Whole input | 1 | 804,069 | 698,828 | 2,810,784 |
| 32,768 | 1 | 765,330 | 698,805 | 8,232,075 |
| 32,768 | 2 | 764,854 | 698,610 | 15,810,582 |
| 16,384 | 2 | 757,299 | 698,746 | 21,411,217 |
| 8,192 | 4 | 750,497 | 698,468 | 70,759,211 |

Only ptt5 and sum improve under strict splitting in this sweep.
The 8,192/4 plan saves 77 and 283 bytes respectively. The extra
work is substantial, and ptt5 saves more with longer candidate
segments. The greedy path benefits more from these optimizations.

[Generated inputs](../RCompress/Experiments/Shifts.lean) expose
different behavior. On eight disjoint 8 KiB alphabet regions
the strict whole block occupies 43,310 bytes. The 8,192/4 search
uses 36,364. Alternating uniform random regions and zeros selects
alternating stored and dynamic blocks. Repeating a 32 KiB random
half selects a stored block followed by a dynamic block that can
copy from it. For uniform pseudorandom bytes the stored fallback
wins. [All 40 records](Data/BlocksSynthetic.csv) include the
uncompressed sizes and traces. No CPU speed is inferred.

## Reproduce

Use [the corpus protocol](Corpus.md). Run from repository root.

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe BlockStudy | cmp - Research/Data/BlocksSynthetic.csv
lake exe BlockStudy .research-cache/corpus/*.bin | cmp - Research/Data/Blocks.csv
v=.lake/build/bin/Vectors
for f in .research-cache/corpus/*.bin; do
  for mode in greedy strict; do
    "$v" blocks "$mode" deflate 32768 2 16 < "$f" > "$f.$mode.blocks"
    "$v" inflate 1100000 < "$f.$mode.blocks" | cmp - "$f"
    { head -c 10 "$f.index.gz"; cat "$f.$mode.blocks"; tail -c 8 "$f.index.gz"; } |
      gzip -dc | cmp - "$f"
  done
done
mkdir -p .research-cache/shifts
for name in uniform alphabets bursts repeated; do
  f=".research-cache/shifts/$name"
  "$v" distribution "$name" </dev/null > "$f"
  for mode in greedy strict; do
    "$v" blocks "$mode" gzip 8192 4 16 < "$f" > "$f.$mode.gzip"
    "$v" blocks "$mode" zlib 8192 4 16 < "$f" > "$f.$mode.zlib"
    gzip -dc < "$f.$mode.gzip" | cmp - "$f"
    pigz -dc < "$f.$mode.zlib" | cmp - "$f"
    "$v" gunzip 65536 < "$f.$mode.gzip" | cmp - "$f"
    "$v" unzlib 65536 < "$f.$mode.zlib" | cmp - "$f"
  done
done
```

For matching gzip envelopes use the [writer protocol](BoundedWriter.md).
The 22 raw outputs passed Lean and GNU gzip checks. All 16 generated
wrappers passed Lean and external checks. The phase cases are available
as `Vectors phase input`, `Vectors phase fixed` and `Vectors phase stored`.
The [tests](../Checks/Partitions.lean) cover all eight starting phases,
preset wrappers, 68,970 enumerated stored or literal paths and a
three-way search with all 192 resulting streams decoded.

For a future implementation keep absolute unrounded costs, a
predecessor reference and a reproducible block recipe. Trim history
without resetting it. Keep the final flag independent of the cost,
and delay byte rounding until the selected stream is finished.
Consider rebuilding only selected payloads or sharing one match
index across the candidate arcs. Any added cross-block state must
be included in the label or separately proved irrelevant to
successor costs.
