# Exact size classes over legal Brotli declarations

## Observation model

Fix a [phase-independent program](BrotliModeRows.md). Ask only
for serialized byte sizes. For ordinary windows let B be a
positive bound on size with exponent 16, the shortest opening
field. Larger openings may cost one more byte. Two programs
are equivalent if their sizes agree at every ordinary exponent.
Queries concern lengths. Decoding at a different exponent
still requires the [address condition](BrotliAddresses.md).

Let k be the [closed suffix price](BrotliModePrice.md) in bits,
q = floor(k/8) and r = k mod 8. The base length is q+1 bytes.
The answer vector has only three forms.

| Band | r | WBITS length 1 | Length 4 | Length 7 | Possible q |
| ---: | --- | ---: | ---: | ---: | --- |
| 0 | 0, 1 | q+1 | q+1 | q+1 | ≥9 |
| 1 | 2, 3, 4 | q+1 | q+1 | q+2 | 0 or ≥4 |
| 2 | 5, 6, 7 | q+1 | q+2 | q+2 | ≥0 |

The first four numeric columns follow from rounding k plus
the opening width. The last column is a statement about
actual wire grammar. [PriceBucket](../RCompress/Cost/PriceBucket.lean)
and [PriceIndex](../RCompress/Cost/PriceIndex.lean) prove the
distinguishability test, including equivalence to queries at
the three legal exponents 16, 18 and 10.

## Why the gaps are real

- A bare ending has k = 2. An initial metadata tag forces
  residue 6 or 7. See [TagFloor](../RCompress/Cost/TagFloor.lean).
- A raw block cannot be last. The smallest form contributes
  20 header bits, at least one byte, and a rounded nonempty
  continuation. It forces residue 4 at a cost of at least 36
  bits. A wider header must describe enough data to be beyond
  every gap.
- A coded row takes at least 20 framing bits and 47 control
  bits. [CodingFloor](../RCompress/Cost/CodingFloor.lean)
  adds at least one bit for each of three categories, six
  parameter bits, two literal mode bits and two tree counts.
  The three book families cost at least 12, 12 and 10 bits.
  The bound follows from the [prefix grammar](../RCompress/Cost/BookFloor.lean)
  and holds even for a zero-bit command path. Thus the first
  multiple-of-eight neighborhood eligible for band zero
  starts at 72. No assumption that all widths or categories
  are actually used is needed in this lower bound.

## Constructive converse

[PriceWitness](../RCompress/Experiments/PriceWitness.lean)
builds the ending, a last empty metadata row of price seven,
arbitrarily many empty nonfinal metadata rows before an
ending, and one-byte raw prefixes. The latter two families
have prices `14+8n` and `36+8n` for n starting at zero.

[PriceFill](../RCompress/Experiments/PriceFill.lean) fills
the remaining band with singleton literal and command books.
A final insertion of 18 bytes has price 72. The first draft
for price 80 used a 74-bit coded block and a 14-bit metadata
suffix, which instead produces 88. Inserting 34 bytes costs
73 bits and the *final* empty metadata tag adds seven.
Use the 74-bit insertion of 66 bytes with the 14+8n suffixes
for all larger multiples. Every constructed program works in
any environment with any initial history and no address sites.

## Numbering and storage

Order the classes by band 2, 1, 0, then by increasing q
within each. [PriceMinimum](../RCompress/Cost/PriceMinimum.lean)
proves a reversible dense index and a matching lower bound
even when the lower-bound clients need only the universal
witness family. The exact count is

```text
B + 1 + max(0,B−4) + max(0,B−9)
```

It is 3B−12 from B=9 onward. For B=64, 180 alternatives need
eight bits if a fixed-width field must support all of them.
A raw three-length table using one byte per length costs
24 bits under the same bound. For large-window declarations
all WBITS fields occupy 14 bits. [PriceLarge](../RCompress/Cost/PriceLarge.lean)
proves attainability of every byte length from two onwards.
Under an extended-mode byte limit of B≥2 this gives B−1
classes. The two modes have **separate** cost domains. There
is no product lower bound for a single program observed in both.

Precompute the band and q after the price pass. Use quotient
and remainder by three when decoding the dense field, then
one threshold test for the requested opening width. Reject
indices outside the count. This trades arithmetic for storage
and excludes the cost of keeping the backing program.
An index cannot recover the program or its uncompressed bytes.

## Reproduction

`lake exe BRankStudy` checks the [counts](Data/BRank.csv)
for B from 1 through 256, including 95,658 ordinary rank
round trips. `lake exe BRankStudy .lake/brank` emits the
[ordinary representatives](Data/BRankWitness.csv) for B=64.
It checks all fifteen declarations of each of 180 programs
against the parser, ensures distinct answer vectors, and also
generates 63 large-mode sizes. Brotli 1.2.0 decoded all 243
generated files to their expected bytes.

```bash
set -eo pipefail
for f in .lake/brank/*.br
do
  brotli -dc < "$f" | cmp - "${f%.br}.bin"
done
```
