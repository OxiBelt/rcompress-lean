# Four Brotli headers cover the full three-objective frontier

## Question

For one [certified profile](BrotliScan.md), vary the target
exponent in the same ordinary or large-window grammar. Require
every resolved source address to be preserved. Minimize these
three charges independently.

1. Declared window in bytes.
2. Encoded wire length.
3. Number of replacement prefix bytes produced by the
   [first-alignment writer](FirstAlignment.md).

The identity forwards the original unchanged for zero writes.
The prefix charge includes every generated prefix byte, including
bytes that coincidentally equal their source. The cost record
uses wire bits, one round per prefix byte and the declared
window. The optimization is over the specified edit strategy
and address-preserving declarations. It need not find every
coincidental byte equality or the fewest changed memory cells.

## Reduction

[ResizeCost](../RCompress/Formats/Brotli/ResizeCost.lean)
proves the exact objective functions. Ordinary WBITS has
the following lengths under
[RFC 7932 §9.1](https://www.rfc-editor.org/rfc/rfc7932#section-9.1).

| Exponents | Header bits |
| --- | ---: |
| 10 through 15, and 17 | 7 |
| 16 | 1 |
| 18 through 24 | 4 |

Every extended header is 14 bits. Within one bit length the
least admissible exponent dominates all other changed headers.
Retain the original separately for its zero write count.
Ordinary 17 is a second island of seven-bit headers. If the
minimum exponent is below 16, that minimum covers 17. If
the minimum is 16 and the original is different from 17,
then 16 covers 17. The original cannot in that case have a
seven-bit field. If the minimum is 17, it is already retained.

[ResizeCover](../RCompress/Formats/Brotli/ResizeCover.lean)
proves that the original, the [minimum](BrotliAddresses.md),
ordinary 16 and ordinary 18 cover every feasible alternative.
Check admissibility and remove duplicates before comparing.
[ResizeFront](../RCompress/Formats/Brotli/ResizeFront.lean)
proves exact Pareto membership, the four-entry bound and
successful decoding of every selected output. After measuring
the source the menu has constant size, at most sixteen dominance
tests before considering short-circuiting, irrespective of
the length of the compressed stream.

## Tight example and evidence

[FourHeaders](../RCompress/Experiments/FourHeaders.lean)
gives a five-byte file consisting of a one-byte raw block
and empty final metadata. All four declarations are efficient.

| WBITS | Window | Wire bytes | Prefix bytes |
| --- | ---: | ---: | ---: |
| 24 | 16,777,200 | 5 | 0 |
| 10 | 1,008 | 6 | 4 |
| 16 | 65,520 | 5 | 3 |
| 18 | 262,128 | 5 | 1 |

`lake exe BOptStudy` checks [38,808 modeled
cases](Data/BOpt.csv) against direct enumeration and independent
pricing of all legal exponents. It uses every original declaration
and address class, all eight alignment residues and three leading
length ranges. The ordinary set contains 432 four-point cases.
The extended set has at most two points in these trials.
`lake exe BOptStudy .lake/bopt` emits the
[tight case](Data/BOptSharp.csv).

For the [workload results](Data/BOptCorpus.csv) run

```bash
set -eo pipefail
export LC_ALL=C
.lake/build/bin/BOptStudy .lake/bopt .research-cache/corpus/*.bin
for file in .lake/bopt/*.br
do
  brotli -dc < "$file" | cmp - "${file%-*}.bin"
done
```

Twenty external files have two efficient points, nine have
three and fifteen have four. All 127 workload points and the
four example points matched Lean and Brotli CLI 1.2.0. For
`alice29.txt` at quality 11, retaining WBITS 24 and changing
to 18 both cost 46,487 wire bytes. A one-byte replacement
lowers the declaration to 262,128. Whether this changes an
implementation's actual buffer depends on its allocation
policy. Other workloads can face an entire prefix rewrite
for their minimum, so keep the alternatives visible.
