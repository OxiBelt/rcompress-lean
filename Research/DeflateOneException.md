# When the second price is needed

The [endpoint formula](DeflateHeaderEndpoints.md) asks
for F(0) and F(7). For a fresh zero run of length n,
compute F(0) first. This is the price with long commands
disabled. Derive F(7) as follows.

- Below eleven, the whole column is constant.
- From eleven through 138, a single long command
  suffices. Take the lesser of 14 and the available
  F(0), using 14 when F(0) is absent.
- Beyond 138, the [long-only cut](DeflateLongBracket.md)
  at price seven either supplies 14 ceil(n/138) or
  leaves a second solve.

[ColdLimit](../RCompress/Cost/ColdLimit.lean) proves
the first two cases by moving assignments with zero
long commands between tariffs. [SparseEndpoints](../RCompress/Algorithms/SparseEndpoints.lean)
preserves the complete response table and limits every
second solve to n > 138 with a remainder from 1 through
31. Remainder 31 requires simultaneous unit prices on
direct zero and 17. A complete transmitted tree with
active 18 cannot have those prices. An internal tariff
table can still include them.

## Why there is at most one exceptional run

Length alone would permit two 141-zero runs in a vector
of 283 positions separated by another width. Such a
vector has a zero at position 256 and is unavailable.

[LongMultiplicity](../RCompress/Cost/LongMultiplicity.lean)
uses the compulsory live end marker. There are at most
61 positions after it. Any zero run needing a second
solve must lie entirely before it, and 256 positions
are insufficient for two lengths of 139. The proof
works directly on the combined list of runs, including
any that cross the data alphabet boundary.

[LongPair](../RCompress/Experiments/LongPair.lean)
gives a complete writable book with a qualifying 141-zero
run, and the two-exception counterexample when the
marker condition is dropped. This is sharp for the
specified endpoint algorithm. Some particular price
triples may admit additional deductions.

## Implementation and checks

Scan the run lengths before filling the table. The only
possible expensive residue in an admitted header occurs
between lengths 139 and 169 inclusive. Use the exact
test for each price triple. For a batch of ordinary
headers with several such runs on different files,
retaining the exceptional calculation can save a solve
when a length and price triple recurs. There is no
claim that doing so repays a cache lookup.

`lake exe DZCurveStudy` tries the [full grid](Data/DZCurve.csv)
of 319 individual lengths and 512 short-price triples,
with a [smaller routine check](Data/DZCurveQuick.csv)
available via `--quick`. The new and original endpoint
records agreed for all 163,328 entries. The new algorithm
requested a second evaluation 30,736 times. For lengths
through 256 there were 15,368 such requests. Over the
larger isolated-run domain, 62 lengths triggered at
least one, compared with the 53 where observing only
F(0) actually lost information. This gap motivates
retaining the distinction between a sufficient test
and a minimum number of observations.

The study also makes complete data books with an end
marker, a leading zero run of each length 0 through
256, and a zero distance vector. The example price
triple needed a second call in 60 of these headers.
No book required two exceptional runs.
