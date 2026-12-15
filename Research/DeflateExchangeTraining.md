# When is another tree exchange worthwhile?

[ExchangeTraining](../RCompress/Formats/Deflate/ExchangeTraining.lean)
fixes one valid tokenization. Start with the trained
DEFLATE trees and the metadata fields selected by the
original run encoder. Keep the symbol frequencies and
these fields through successive [exchange scans](DeflateExchangeWindow.md).
Rebuild the affected price views as the runs change.
Commit only strict improvements. Fall back to the
original book if field selection fails.

## What terminates and what improves

The original-price objective is a natural number. Each
move consumes at least one unit. The proof of `finish`
allows an additional probe to certify stationarity at that
price vector. With a smaller fuel limit, exhaustion alone
does not certify a local optimum. Multiple simultaneous
moves, price changes and altered token paths are outside
that optimality statement.

At emission optimize the metadata again. Reusing the old
fields was still feasible, so the final raw bit length
plus the accumulated forecast cannot exceed the initial
length. `no_growth` carries this to packed bytes with
a floor on the forecast divided by eight. `gzip` and
`zlib` give lossless wrapper results, including a matching
optional zlib history. These results cover the single
final dynamic block emitted here.

For F permitted rounds, `tuned` proves at most F calls,
5,406 candidate scores per call and at most one accepted
exchange per call. These bounds omit parse cost, table
updates and final coding. A future encoder should expose
a budget and preserve the zero-round path. Do not
translate score counts into processor time.

## Workload decisions

[XChooseStudy](../XChooseStudy.lean) runs budgets
0, 1, 4 and 24. For each input, retain every nondominated
combination of raw bytes, calls, offers and peak offers.
At the largest budget check the final score against all
legal pairs and require stationarity if fuel remains.
Both wrapper readers must leave the supplied tail intact.

- Of [six generated inputs](Data/XChoose.csv), only
  `mixed` saved bytes, from 980 to 978. The three-bit
  reduction for `cycle` disappears on packing.
- The [eleven corpus inputs](Data/XChooseCorpus.csv)
  give 25 moves in 36 calls and 39,799 scores at budget
  24. The 76 predicted bits became 87 bits after final
  pricing. Aggregate raw bytes fell from 706,650 to
  706,640. Five files improved. For `kennedy.xls` the
  first call already saves both bytes. For `fields.c`
  a later call saves a second byte. For `ptt5` a
  2,147-offer scan finds nothing.

This modest gain over the trained baseline motivates
screening rather than unconditional iteration. The
corpus is evidence about those inputs only.

## Replay

The first command needs no external data. For the second
use the local inputs described in [DynamicBooks](DynamicBooks.md).
The external tools check the generated wrapper vectors.

```bash
set -eo pipefail
lake exe XChooseStudy .lake/xchoose | cmp - Research/Data/XChoose.csv
lake exe XChooseStudy .lake/xchoose .research-cache/corpus/*.bin | cmp - Research/Data/XChooseCorpus.csv
for input in .lake/xchoose/*.data; do
  gzip -dc "${input%.data}.gz" | cmp - "$input"
  pigz -dc "${input%.data}.gz" | cmp - "$input"
  pigz -dc "${input%.data}.zz" | cmp - "$input"
done
```
