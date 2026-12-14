# Locating canonical code boundaries in 56 bits

## Why omit the symbol?

The [Zstandard size evaluator](ZstdInspect.md) must validate Huffman
streams even though it does not need the literal values in a
checksum-free frame. For the longer-first canonical assignment of
[RFC 8878 §4.2](https://www.rfc-editor.org/rfc/rfc8878#section-4.2)
the width histogram determines every boundary. The location of
the next boundary is enough to count symbols and check an exact
end. It does not suffice to reproduce literal values.

## Threshold derivation

Let `c[k]` be the number of width-k leaves. At level zero there is
one open node. Let `A[k]` be the number still open at level k.
Then `A[k+1] = 2 A[k] − c[k+1]`. The open nodes occupy the
lowest ranks. The next leaf band occupies exactly
`[A[k+1],2 A[k])` by the formula for canonical numerals. The
[threshold proof](../RCompress/Prefix/PrefixThreshold.lean)
constructs the symbol for each member of that band by inverting
its occurrence rank. Conversely, any code of width k+1 crosses
from a rank below the threshold at k to one at or above the
threshold at k+1.

After reading i high bits let R[i] be their integer value. All
comparisons `R[i] < A[i]` that succeed form an initial segment.
For m available lookahead bits, count successes at levels 0
through m. The count is the exact width w if w ≤ m. A result of
m+1 means no code completed. [ThresholdWidth](../RCompress/Prefix/ThresholdWidth.lean)
proves equality to the actual canonical parser with the symbol
erased. That proof includes incomplete width sets satisfying Kraft.

## Byte lanes

For a complete Zstandard book with at most 256 entries extend
the Kraft computation to depth 11. `A[11]=0`. Depth zero always
succeeds. At most ten variable comparisons remain. Each open
node has at least two descendant leaves. Hence every threshold
fits in 0 through 128. At levels 8 through 10 the
[deeper rank bounds](../RCompress/Prefix/HighRanks.lean) sharpen
this to at most 127. [ThresholdBounds](../RCompress/Prefix/ThresholdBounds.lean)
proves the exact field budget used below, including extension
of every valid on-wire book.

Take up to eleven bits into a high-order integer x of actual
width m. Compute independent lanes for i from 1 through
`min(10,m)`. Each extracts `x >> (m−i)`, saturates it at 255
and compares it as an unsigned byte to A[i]. Return one plus
the population count of true lanes. Ignore the constant-zero
threshold at i=11. If the result exceeds m, fail before advancing.
[ThresholdSIMD](../RCompress/Prefix/ThresholdSIMD.lean) proves
the abstract lane reduction equal to the scalar reader, including
short tails. The Lean code includes a false sentinel lane on a
full peek. It uses mathematical division and list operations.

[ThresholdPack](../RCompress/Prefix/ThresholdPack.lean) packs
the ten values in order from the low end into a 56-bit word,
using 2,3,4,5,6,7,8,7,7,7 bits. A full tree with 256 leaves
of width eight forces the first seven high bits. For k from 8
through 10, use leaves at widths 1 through k−6 followed by 128
leaves at k+1. Threshold k is 64. The summed lower bound is
therefore **56 bits for independently sized direct unsigned
fields** on the class of complete width sets with up to 256
slots and depth at most eleven. Joint coding can exploit
dependencies between levels.

[ThresholdQuotient](../RCompress/Prefix/ThresholdQuotient.lean)
proves the signature exactly characterizes the success predicate
over all single-code bit inputs. For any level whose threshold
differs, issue a query of that length at the smaller threshold.
One code finishes in precisely one of the two books. Consequently
equal signatures can share this validator even when all literal
assignments differ. A checked negative example also rules out
truncating ranks modulo 256. On the k=10 witness above and
11-bit integer 1024 it yields three instead of one.

## Evaluation

`lake exe ZThresholdStudy` reproduces the
[exhaustive prefixes](Data/ZThreshold.csv). The generator visits
115 complete histograms up to ten leaves by counting internal
nodes. Each appears once with consecutive slots and once with
reversed sparse slots. It also runs the ten field witnesses, with
repetitions, giving 240 rows. Every bit string of length 0 through
11 is compared with the corresponding canonical tree parser.
There are 982,800 queries, 978,853 successful reads and 1,056
disagreements for the discarded wrapping alternative.

The signature costs seven payload bytes. Keeping the unpacked
row requires ten threshold bytes excluding metadata and alignment.
The lane strategy uses one peek, at most ten variable comparisons,
shifts and saturations, a mask reduction and a bounded advance.
This experiment charged 9,339,360 variable lane comparisons versus
2,482,455 bits consumed by successful scalar parses. Increased
aggregate work is a serious cost for short codes. A possible
advantage comes from the shorter dependency chain with actual
parallel lanes or reduced table footprint. Hardware validation
remains open. Packing, unpacking and the prototype's repeated
prefix counts during row construction must be charged separately.
An implementation can build a histogram and advance the recurrence
once per level.
