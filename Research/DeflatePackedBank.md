# A 320-byte bank for one code-16 price

Use the [40-bit column representation](DeflatePricePacking.md)
to replace a list of long-command prices with one fixed
size field. Within one price of 16, index 64 cells by
8 times the price of 17 plus the direct zero price.

[CompactResponses](../RCompress/Algorithms/CompactResponses.lean)
forms the eight aggregate optional responses from the
endpoint summaries. It keeps the small working array
while packing, avoiding repeated aggregation at the
same price. The proof concerns the complete value
observed at each query, including failure.
[CompactSearch](../RCompress/Algorithms/CompactSearch.lean)
uses the bank after the residual-capacity test in the
full metadata optimizer. At any valid width counts,
the ordered table of candidates agrees with the
uncached arithmetic search. [PackedColumns](../RCompress/Formats/Deflate/PackedColumns.lean)
proves byte identity for the resulting raw stream and
whole-header optimality under the complete rule for
fixed data books.

## Storage versus work

[CompactColumnSpace](../RCompress/Cost/CompactColumnSpace.lean)
proves the 64-field bit payload is 320 bytes. Eight
independent 12-bit prices per entry would require
768 bytes. A 12-bit price holds the 2,226-bit price
bound and a reserved value for absence. Each command
costs at most seven bits per represented width under
transmitted price limits. The 448-byte saving assumes
packed data. It excludes layout rounding, the table
of band offsets, temporary cells, capacity search,
the winning commands and Lean runtime overhead.

A query can require up to 25 coefficient probes just
to decode the five-entry tail after identifying the
leading increment. This bound is attained in testing.
Count band selection, division, the sum of the queried
increments and any cost of unaligned loads separately.
If storage is inexpensive, a direct eight-price vector
can remain preferable. In a streaming implementation
keep one bank for one value of 16 and discard it before
building the next. Multiple independent banks enable
concurrent searches at higher peak space.

## Tests

Run `lake exe DZBankStudy` for [four isolated cases](Data/DZBank.csv).
For the [eleven files](Data/DZBankCorpus.csv) prepare the
[trained data](DynamicBooks.md) and run

```bash
set -eo pipefail
export LC_ALL=C
lake build DZBankStudy
.lake/build/bin/DZBankStudy .research-cache/corpus/*.bin | cmp - Research/Data/DZBankCorpus.csv
```

For each data book the harness checks every one of
4,096 table queries, verifies the summary after index
reconstruction, compares the exact header against the
uncached writer and rereads the data alphabets. For
the corpus it also checks whole raw byte identity
and Lean gzip recovery. The isolated examples can
include 32 distance widths. No external acceptance
is inferred for those headers.

The `decode_tail` column counts tail probes for
**one unpack per available enabled record** over all
eight banks. It excludes the other work of the full
solver. The corpus sum is 34,311
with per-record peak ten. The sharp input reaches
25 with 6,623 probes across its records. The alternating
and dense examples have constant slopes and no tail
search probes. Keep the costs separate for each
input when comparing alternatives.
