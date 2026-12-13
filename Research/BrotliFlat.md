# Exact prices for flat Brotli codes and a final-insertion writer

A flat main alphabet at depth d uses canonical d-bit numerals for
symbols 0 through 2^d−1. All higher positions are inactive. This is
a restricted choice of the **main alphabet**. The minimum below is
over **all** [RFC 7932 simple and complex spellings](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.4)
of that alphabet. The result also gives an executable shortcut for
the [general search](BrotliBooks.md).

## Header theorem

[FlatCost.best](../RCompress/Cost/UniformOptimum.lean) states that the
constructed header is accepted with the code, leaves any remaining
bits intact and has minimum length against all accepted competitors
with matching support and word lengths. The result applies for
1 ≤ d ≤ 15 and any declared size N ≥ 2^d. Depths 11–15 are
mathematical extensions at the prefix-grammar level. The requested
formats have no Brotli alphabet of that size.

| Depth | Complex minimum, bits | Construction |
|---|---:|---|
| 1 | 12 | Two direct commands |
| 2 | 14 | Four direct commands |
| 3 | 18 | Eight direct commands |
| 4 | 25 | A direct command followed by two tag-16 digits |
| 5 or 6 | 28 | A direct command followed by three tag-16 digits |
| 7 | 32 | Singleton auxiliary code, all direct |
| 8 | 28 | Four unused fillers and four tag-16 digits |
| 9–15 | 32 | Singleton auxiliary code, all direct |

At d = 1 or 2 also take the minimum with the simple price
4 + 2^d × alphabetBits(N) + [d = 2]. The simple price wins at N = 2
or 4 respectively, but loses for a literal book at N = 256.
The [direct emitter](../RCompress/Formats/Brotli/FlatDirect.lean)
uses a two-entry auxiliary code for depths 1 through 6. For the
first three depths skip 0, 0 and 2 fields respectively, then
transmit lengths 1,1 and use the appropriate codeword. For depths
4 through 6 skip three, give the literal and tag 16 one bit each,
and fill through position nine in transmission order. The previous
anchor initially equals eight, which explains the exceptional
price at that depth. [FlatTiny](../RCompress/Formats/Brotli/FlatTiny.lean)
checks the simple alternatives and canonical order.

## Lower bound

1. Any singleton auxiliary code costs at least 32 bits. A regular
   auxiliary code has mass 32. The mass at depth v is at most
   four times the cost of transmitting v. The fields therefore
   cost at least eight bits. With only direct symbols the result
   including the mode is at least 10 + 2^d.
2. Write e(v) for the field cost above the two-bit floor. For
   every positive auxiliary depth v and positive use count n,
   e(v) + vn ≥ n+2. [FlatFee](../RCompress/Cost/FlatFee.lean)
   proves this and shows that distinct used symbols receive
   distinct field charges even after permutation, HSKIP and
   implicit trailing zeros.
3. With k positive repeat digits, l direct commands and m transmitted
   fields, the lower bound is 2 + 2m + l + 3k + 4 if d differs
   from eight. One direct symbol is mandatory in that case.
   At depth eight use +2 in place of +4. The repeat field
   forces m ≥ 6. At d ≥ 7 except eight the direct field forces
   m ≥ 7. The [pooling lemma](BrotliRuns.md) gives 2^d ≤ l+C(k),
   with C(1) = 6, C(2) = 22 and C(3) = 86. Four or more digits
   meet the required lower bound directly. The smaller cases are
   discharged separately in [FlatSpan](../RCompress/Cost/FlatSpan.lean).
4. [FlatMinimum](../RCompress/Cost/FlatMinimum.lean) derives the
   premises from the parser, including the case of arbitrary
   inactive trailing symbols. [FlatDispatch](../RCompress/Algorithms/FlatDispatch.lean)
   recognizes an initial flat run and trailing zeros and otherwise
   calls the [shared-table search](BrotliFactors.md). The writer
   preserves the same minimum header bit count.

With known d the direct form emits at most 32 bits and performs no
knapsack search. From an existing width array, recognition scans
the first run and the suffix. This extra pass can lose on nonflat
inputs. It is optional for clients already aware of their alphabet.

## From a header to a stream

[InsertBook](../RCompress/Formats/Brotli/InsertBook.lean) separates an
encoder book into header bits and the word associated with each symbol.
A client proves that an accepted decoder book agrees on the symbols
used. The literal loop handles arbitrary previously inserted bytes and
a general literal alphabet, with one context tree. [InsertBlock](../RCompress/Formats/Brotli/InsertBlock.lean)
proves the complete compressed final meta-block. Use a normal 16-bit
window, no type switching, mode zero, one literal tree, a singleton
command tree for the entire insertion and a singleton distance-zero
tree. The command's copy is never executed because the insertion
reaches MLEN. The statement holds for 1 through 16,777,216 bytes
and arbitrary supplied contexts and dictionaries.

[InsertPack](../RCompress/Pipeline/InsertPack.lean) proves equality
with the independent bit-list writer. The cached table has 256
entries of at most 15 bits each. The pending reservoir needs capacity
22 or more because up to seven bits can remain after draining.
The executable uses capacity 64. This bound applies to the pending
field accumulator. Input, output, code tables and encoder workspace
are separate.

For a fixed final command on n bytes the variable price is

```text
minimumHeader(256,d) + n × d.
```

[LiteralWidth](../RCompress/Cost/LiteralWidth.lean) characterizes the
minimum positive width from the largest symbol. For every such width
except seven, the narrowest choice minimizes the total. At seven,
compare 32+7n to 28+8n. Eight wins below four bytes and ties at
four. [FlatLiteral](../RCompress/Formats/Brotli/FlatLiteral.lean)
proves optimality against any flat book that sends the same bytes
with the same insertion structure, including monotonicity through
final byte rounding. With a single byte of value 64 the two full
files occupy 13 and 12 bytes respectively. A singleton main code,
a shifted active range, a copy, a different command tree or a stored
meta-block is outside this optimum.

[FlatPass](../RCompress/Algorithms/FlatPass.lean) accumulates length
and maximum together. It calculates the exact byte count before
emission. The optional stored comparison chooses stored blocks on a
tie, for empty input, or beyond a single meta-block. The stored
control uses the existing 65,536-byte block policy. It makes no
claim of globally minimal uncompressed framing.

## Results and reproduction

[FlatStudy](../FlatStudy.lean) checks all symbols of every mathematical
flat depth and compares against the independent whole-header search
on the tested sizes through 1,128. [The depth table](Data/FlatSizes.csv)
includes minimum, literal, command and largest theoretical distance
alphabet sizes. Those are prefix-level tests. Distance symbols
can be subject to [additional restrictions](BrotliCutoff.md).
The small-input oracle varies length from 1 through 16 and maximum
from 0 through 255. It materializes every eligible flat width and
compares both bit and byte lengths. All 4,096 cases passed. The
exception at width seven saved bits in 192 cases and bytes in 64.

The [per-file results](Data/FlatCorpus.csv) keep stored, always-eight,
flat and selected sizes separate. Across the 2,810,784-byte corpus
they total 2,810,942, 2,810,941, 2,660,321 and 2,660,301 bytes.
Seven-bit literal blocks account for most gains. On cp.html and
sum.bin stored blocks won. On kennedy.xls and ptt5 even eight-bit
literals beat the specified stored control through a smaller header
count. The study does not establish that a general LZ codec benefits
by the same amount. A stored block avoids entropy decoding entirely.

```bash
set -euo pipefail
export LC_ALL=C
lake build Vectors FlatStudy
exe=.lake/build/bin/FlatStudy
v=.lake/build/bin/Vectors
$exe --sizes | cmp - Research/Data/FlatSizes.csv
$exe --oracle
$exe --vectors .lake/flat-vectors
for f in .lake/flat-vectors/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/flat-part.csv
    if [ "$first" = yes ]; then head -1 .lake/flat-part.csv; first=no; fi
    tail -n+2 .lake/flat-part.csv
    for cmd in br-flat br-flat-auto
    do
      $v "$cmd" < "$f" > .lake/data.br
      brotli -dc .lake/data.br | cmp - "$f"
      $v unbr 1100000 < .lake/data.br | cmp - "$f"
    done
  done
} | cmp - Research/Data/FlatCorpus.csv
for n in 1 3 4 65535 65536 65537 1048575 1048576 1048577 16777215 16777216 16777217
do
  head -c "$n" /dev/zero > .lake/source
  cmd=br-flat
  if [ "$n" -gt 16777216 ]; then cmd=br-flat-auto; fi
  $v "$cmd" < .lake/source | brotli -dc | cmp - .lake/source
done
```

Use the [corpus setup](Corpus.md) for the input files. Brotli CLI
1.2.0 passed all 80 generated fixtures, the 12 size boundaries and
the two modes on all 11 files. The Lean decoder also recovered all
80 fixtures and all 22 corpus encodings. At 16,777,216 zero bytes
the one-bit plane occupied 2,097,165 bytes. The oversized vector
took the all-stored fallback. A constant stream is useful for a
field boundary test. A singleton literal book would be much cheaper
on that distribution.
