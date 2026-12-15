# Drop impossible width candidates before evaluating them

The [first arithmetic writer](DeflateArithmeticHeader.md)
uses a bounded ordered menu. When the number t of long
commands is fixed, the row at zero-based index j has
minimum consumption at least 11t+3j. The first row has
no 17. On later rows the fixed counts include either
j short zero commands or one short zero and j−1 repeats.

[FeasibleRows](../RCompress/Algorithms/FeasibleRows.lean)
proves this lower bound by position. Retain at most

```text
1 + floor(max(0,n−11t)/3)
```

rows. No legal candidate can occur in the omitted tail.
[CutArithmetic](../RCompress/Algorithms/CutArithmetic.lean)
proves equality of the entire filtered list. The
construction preserves ordering, tie behavior and
fees even with missing symbols.

## Sharp budget

Charge one unit per attempted row, with one extra unit
for a pure long proposal when considered. For n from
one through ten, only t = 0 is possible, so at most
1 + floor(n/3) ≤ n attempts remain. For n ≥ 11 even
the original seven fit in n. A complete combined width
vector has at most 318 positions. [TrimmedCounts](../RCompress/Cost/TrimmedCounts.lean)
proves the corresponding sharp 318-attempt bound per
pricing pass for any tariff. The earlier alternating
example now takes exactly one attempt at each position.

[TrimmedPrices](../RCompress/Formats/Deflate/TrimmedPrices.lean)
connects the result to the bit-level optimizer.
[UnitScreening](../RCompress/Cost/UnitScreening.lean)
also replaces the unit-price DP used in the three
[screening corrections](DeflateShortRuns.md) with
one shared arithmetic pass and proves the exact same
bound. It still needs the small mandatory-event
prefix-code optimizations.

## Measurements

[55 synthetic and extremal prices](Data/DZThin.csv)
went from 1,542 arithmetic attempts to 567. A single
adversarial case accounts for 795 of the 975 eliminated
attempts. That case needs only 318 DP command trials
too, so the original arithmetic method was particularly
unattractive on this input. The empty block takes
three new attempts in each of the three price tables.
Its DP considers 26,628 command options per table.

Across [33 corpus prices](Data/DZThinCorpus.csv)
the attempt counts were 5,553 before and 4,349 after
the cut. All selected commands retain their original
ordering in the candidate lists. The independent DP
gave the same price for each trial. The unit screening
charge is listed separately. The harness repeats it
across the tariff rows for the same data book, so a
port should cache that result.

The cut adds a subtraction, a division by three and
an upper bound. A future implementation can stop
forming rows at that limit. Savings depend on the
distribution of short zero runs, available symbols
and actual arithmetic costs. No processor-time
conclusion is implied.

Prepare [the inputs](DynamicBooks.md) and run

```bash
set -eo pipefail
export LC_ALL=C
lake build DZThinStudy
lake exe DZThinStudy | cmp - Research/Data/DZThin.csv
.lake/build/bin/DZThinStudy .research-cache/corpus/*.bin | cmp - Research/Data/DZThinCorpus.csv
```
