# Trained Zstandard literal sections

## Result

The new [frame engine](../RCompress/Formats/Zstd/LiteralEngine.lean)
connects any verified block-local parser to all four literal modes.
It keeps the prior tree on raw, RLE, reuse and plain-block paths.
Only an accepted block with a newly transmitted tree updates that state.
Sequence tables remain predefined when sequences are present. The
[frame profile](ZstdGroups.md) and the two interpretations of the
distance boundary are unchanged.

For the **same input and incoming tree**, the selected section costs
at most 106 extra bytes for fewer than 1,024 literals and at most
109 otherwise, compared with any section in the independent grammar.
A prior tree must have depth at most eleven. These are additive upper
bounds, with no claim of sharpness. The proof includes arbitrary
supported fresh trees and legal alternative header spellings.

The comparison is local. Choosing a different tree can change the next
section. There is a whole-frame no-regression theorem against the same
parser with explicit offsets and raw/RLE literals. For the optimized
offset baseline the proved comparison is per block at the same
incoming state. Greedy selection across a frame can diverge from that
state. A new compressed block can change repeat offsets that would
have been retained on the plain path.

## Algorithm and proof map

1. Gather the literal subsequence in order. Count byte symbols, keep
   indices through the maximum observed byte and train
   [sparse package-merge](PackageMerge.md) with maximum width eleven.
   Skip training for constant and empty inputs. When at least two
   symbols occur the result fills the Kraft capacity. The proof rules
   out degeneracy using uniqueness of the rank of a one-bit word.
2. Remove empty levels until the maximum width is attained. Convert
   width zero to weight zero and a nonzero width `k` to `d+1-k` at
   actual depth `d`. Omit the highest present byte. This byte must be
   active. The omitted mass is a positive power of two, giving the
   inferred final leaf. At least one weight equals one, including the
   case where only the omitted leaf witnesses that fact.
   [FullWeights](../RCompress/Formats/Zstd/Huffman/FullWeights.lean)
   and [TreeTraining](../RCompress/Formats/Zstd/Huffman/TreeTraining.lean)
   prove `Complete`, exact support and universal payload-bit optimality
   even against incomplete rivals with unused symbols.
3. Use the [weight serializer](WeightBank.md), bounded by 108 bytes
   including the tag. For a fresh or reused tree, test that every
   literal is active. The same width lookup increments a bit count.
   For four streams sum the separately rounded byte counts. Add
   six jump-table bytes. The first three lanes have length
   `ceil(n/4)` and the fourth gets the remainder. Check the size
   fields and effective header against
   [RFC 8878 §3.1.1.3.1](https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.3.1)
   with [erratum 7297](https://www.rfc-editor.org/errata/eid7297).
4. Let `B` be total payload bits. One stream costs
   `floor(B/8)+1`. For four streams the cost is six through nine
   bytes larger because the sum of four floors loses zero to three
   versus the floor of their sum. A binary code on 24 and 32 symbols
   attains both ends. One stream dominates in bytes when legal.
   If `n < 1024` and the single stream overflows the compressed size
   field, raw storage beats four streams too. For `n >= 1024` the
   one-stream size field cannot hold the regenerated count. Thus a
   size-oriented selector needs just one layout per tree.
5. Quote a header of three bytes for `n < 1024`, four for
   `1024 <= n < 16384`, five otherwise. If the candidate strictly
   improves on raw/RLE storage its payload is smaller than `n`,
   so this quote is exact and encodable. Otherwise discard it.
   [StreamBudget](../RCompress/Cost/StreamBudget.lean) proves both
   directions needed for selection. The explicit four-stream writer
   remains available to test a different parallelism objective.
6. The [preview](../RCompress/Algorithms/LiteralPreview.lean) either
   detects an unsupported byte or predicts the stream cost exactly.
   [LiteralOffer](../RCompress/Algorithms/LiteralOffer.lean) carries
   a deferred writer. [AdaptiveLiterals](../RCompress/Algorithms/AdaptiveLiterals.lean)
   tries storage, reuse if possible and then the new codebook, keeping
   earlier choices on ties. Only the winning proposal writes its full
   literal streams. The prototype may already have computed the new
   tree description. Compare the resulting block with raw and RLE
   blocks before committing state.

[LiteralCanonical](../RCompress/Cost/LiteralCanonical.lean) recovers
the unique compressed streams and a header price floor from the
grammar. [LiteralRegret](../RCompress/Cost/LiteralRegret.lean) compares
the fresh tree with an arbitrary winner. A valid new description needs
at least two bytes. The trained tree has no larger total bit cost. It
can lose up to three bytes of rounding on four streams. This yields
`108-2+3 = 109`. Reuse needs no such allowance. RLE only applies to
a constant string. A flat eight-bit book also bounds trained payload
bits by `8n`.

## Four-symbol exact oracle

[LiteralStudy](../LiteralStudy.lean) enumerates all 13 full ordered
width vectors on four active symbols. The largest depth of a full
binary tree with four leaves is three. This experiment fixes the
support, the weight serializer, a single stream and no prior tree.
It includes raw storage in the section minimum. A separate count
compares whole-block choices with no sequences. It does not optimize
over extra active symbols or other FSE distributions.

Use the three layouts `[0,1,2,h]`, `[0,1,h-1,h]` and
`[0,h-2,h-1,h]` for every highest byte from 3 to 255, deduplicating
the three identical cases at 3. Each frequency independently runs
over powers of two from 1 through 128. Total length is at most 512.
This isolates effects of the two terminal FSE states and the omitted
final weight. [Per-support results](Data/LiteralTrees.csv) retain
each workload separately. The aggregate counts are a diagnostic of
this finite space.

| Observation | Cases |
| --- | ---: |
| Inputs examined | 3,100,672 |
| Trained section above optimum | 6,816 |
| Every winning tree needs more body bits | 6,816 |
| Gap remains after plain-block fallback | 6,350 |
| Solved by one exchange with the inferred final symbol | 5,418 |
| Solved by one exchange touching any of the final three indices | 6,774 |
| Solved by any reassignment of the same widths | 6,774 |
| Require a shape change | 42 |

All observed section gaps were one byte. For bytes `[0,1,2,128]`
with counts `[1,2,32,1]`, the trained widths `[3,2,1,3]`
spend 42 bits and 26 description bytes. Swapping widths at 1 and
128 spends 43 bits and 25 description bytes. Both bitstreams occupy
six bytes. The respective section costs are 35 and 34. With the
one-byte zero-sequence count, the first ties a raw block, while the
second wins. The test suite verifies the serialized lengths.
The exchange is an oracle experiment here. It is outside the trained
selection rule whose performance was bounded above.

## Cross-check and reproduction

Lean and Zstandard CLI 1.5.7 decoded all 36 combinations of the three
[Canterbury](IndexedMatches.md) inputs below, three block caps and four
modes. Each row shows frame **bytes**. `slots` uses greedy parsing and
raw/RLE literals. `trees` adds training and reuse. `trees-only` makes
no matches. `trees-dp` uses the separate bounded path estimator. Depth
16 is a match-search parameter. No compression timing was measured.

| Input | Cap | slots | trees | trees-only | trees-dp |
| --- | ---: | ---: | ---: | ---: | ---: |
| fields.c | 256 | 7,767 | 7,385 | 8,374 | 7,292 |
| fields.c | 4,096 | 4,704 | 4,390 | 7,087 | 4,122 |
| fields.c | 131,072 | 4,120 | 3,917 | 7,106 | 3,585 |
| grammar.lsp | 256 | 2,392 | 2,236 | 2,653 | 2,215 |
| grammar.lsp | 4,096 | 1,626 | 1,489 | 2,246 | 1,388 |
| grammar.lsp | 131,072 | 1,626 | 1,489 | 2,246 | 1,388 |
| xargs.1 | 256 | 3,544 | 3,093 | 3,204 | 3,075 |
| xargs.1 | 4,096 | 2,347 | 2,119 | 2,687 | 1,985 |
| xargs.1 | 131,072 | 2,329 | 2,115 | 2,678 | 1,977 |

```sh
lake build LiteralStudy Vectors
lake exe LiteralStudy | cmp - Research/Data/LiteralTrees.csv
lake exe LiteralStudy --totals Research/Data/LiteralTrees.csv
tool=.lake/build/bin/Vectors
for input in fields.c grammar.lsp xargs.1
do
  for cap in 256 4096 131072
  do
    for mode in trees-only trees trees-dp slots
    do
      "$tool" zstd-code "$mode" "$cap" 16 < "$input" > /tmp/sample.zst
      zstd -qdc /tmp/sample.zst | cmp - "$input"
      "$tool" unzstd 131072 < /tmp/sample.zst | cmp - "$input"
      wc -c < /tmp/sample.zst
    done
  done
done
```

## Implementation handoff

The parser interface and block selector are independent of the literal
policy. Preserve the bound on the literal pool and the selected tree's
exact support. Cache the last accepted fresh tree. Price reuse before
replacement. The width preview has one indexed access per visited byte
per candidate and at most 256 width cells for generated trees. Training
works on at most 256 symbols at depth eleven. Section sizes and all
bit counters fit 32 bits under this profile.

The executable model is block buffered. Computing a lane by dropping
and taking list prefixes adds traversal, and the reference writer
recomputes canonical numerals and constructs individual bits. A packed
writer should precompute the symbol fields and use the preview phases
to place the reverse end markers. Any claim about a throughput change
requires independent future validation. Local size bounds do not choose
a throughput, memory or latency winner.
