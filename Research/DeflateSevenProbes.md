# Seven measurements characterize a positive-width DEFLATE price

Maximal runs of the same positive width can be grouped for
pricing. [Run multiset equality](DeflateDonorGrouping.md) is a
sufficient test, but different multisets can give the same answer
at every command price. This study constructs a smaller exact
test. It applies to the positive widths 1 through 15.

## One run

Let m count repetitions after the required first literal width,
d its direct price and r the price of symbol 16. Zero denotes
unavailability. For a group of j repetitions define C(j) = jd
if r is zero and C(j) = min(jd,r+2) otherwise. The two extra
bits are part of the repeat price. If d is unavailable the run
fails. Otherwise [DPerModel](../RCompress/Formats/Deflate/DPerModel.lean)
proves its price is

    d + md                              when m < 3
    d + floor(m/6) C(6) + C(m mod 6)   otherwise.

C(1) and C(2) in the second line do not mean that symbol 16
can legally encode one or two widths. Redistributing a preceding
six across two repeat commands can absorb the short remainder.
For example, seven repetitions split as three and four when
that is cheaper. The proof reduces the formula to the existing
feasible count problem, including ties and the unavailable case.

## Aggregate statistic

[PriceQueries](../RCompress/Formats/Deflate/PriceQueries.lean)
sums one mandatory fixed count and six coefficients of C(1)
through C(6). The fixed count includes short runs that cannot
use any repeat. A zero fixed count distinguishes an empty group
from one that fails when d is zero. Seven numerical probes suffice, written here as (d,r) pairs.

    (1,1) (1,2) (1,3) (1,4) (2,1) (2,2) (4,1)

The elimination proof `Pulse.unique` first determines the
coefficient of C(6), then works down through the remaining
coordinates. `Pulse.all` gives an equivalence for all prices.
Individual probes need not describe a complete metadata code
book. This result does not assume seven legal wire tariffs are
necessary, nor does it prescribe the best record format.

The statistic takes one additive update per run and seven
natural-number fields per active width. A price query has a
fixed number of arithmetic operations. Implementations can
accumulate all width groups in one traversal using width as
an index. Large unbounded inputs require a range argument for
each counter. Reuse prices only. Reconstruct the command stream
from the actual ordered runs.

## Checks

[DPerStudy](../DPerStudy.lean) compares the formula with both
the independent suffix table and the count solver for 318 lengths
and 64 price pairs. There were 17,808 successes and 2,544
unavailable cases. Charging only full groups and then direct
literals wasted up to 32 bits. It lost on 2,080 cases with
remainders below three.

[DStatStudy](../DStatStudy.lean) enumerates unordered pairs with
a joint length cap. At 318 it performed 1,617,984 table-price
checks and found 1,716 signatures among 25,281 run pairs.
The [run results](Data/DPer.csv) and [pair results](Data/DStat.csv)
can be replayed independently.

```bash
set -eo pipefail
lake exe DPerStudy | cmp - Research/Data/DPer.csv
lake exe DStatStudy | cmp - Research/Data/DStat.csv
```
