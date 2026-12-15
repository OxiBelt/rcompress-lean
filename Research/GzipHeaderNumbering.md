# Dense numbering of distinguished header states

The [equivalence theorem](GzipHeaderQuotient.md)
removes irrelevant register bits in the final fixed
phase. Counting a product of every possible parser
variable would still include many impossible states.
[CBankModel](../RCompress/Formats/Gzip/CBankModel.lean) numbers sums of products for the combinations
that can arise.

## Class map

| Class | Waiting for | Codes |
| ---: | --- | ---: |
| 0 | Fixed opening or flag byte | 4 |
| 1 | Last FHCRC byte | 256 |
| 2 | Positive opaque countdown without CRC or text | 65,535 |
| 3 | Final countdown with projected CRC | 4,294,967,296 |
| 4 | Countdown and one or two strings | 562,949,953,552,384 |
| 5 | Pre-length phase without CRC | 21 |
| 6 | Late pre-length phase with CRC | 38,654,705,664 |
| 7 | Early flag and byte histories | 134,744,072 |
| 8 | Pending high length byte | 3,298,534,884,096 |

For early checked headers keep the original flag
choice and up to three free bytes. After enough
unconstrained bytes the full CRC space becomes
available. Where a waiting state needs no CRC
or strings, a countdown of zero would already have
completed the header. Exclude it. The combined
count is 566,291,572,919,328. Two additional
terminal labels also fit the existing 50-bit width.

## Invariants and consequences

[HeaderNumbering](../RCompress/Formats/Gzip/HeaderNumbering.lean) distinguishes the special opening and final
byte classes from the body states. Within each
body class equality of the continuation language
forces equality of the index. Thawing a packed
valid waiting state may synthesize a different
CRC representative. The complete parse result,
including the exact tail, is preserved for any
subsequent bytes. This is the representation
argument. Minimality also needs a concrete
reachable prefix for every included code.

Implement the numbered sums with checked offsets.
The per-class path has bounded dimension. Restoring
a partial CRC can need a jump or an inverse map.
The smaller population alone saves no bits in a
single fixed-size slot. Its advantage can appear
when batching independent headers.

[CBankStudy](../CBankStudy.lean) walks endpoints and regular interior samples
of all nine intervals. [CKindStudy](../CKindStudy.lean) checks rank after
thawing, and paired completions on representative
states. Replay [CBank](Data/CBank.csv) with `lake exe CBankStudy | cmp - Research/Data/CBank.csv` and [CKind](Data/CKind.csv) with
`lake exe CKindStudy | cmp - Research/Data/CKind.csv`.
