# Arithmetic pricing inside the exact header search

For fixed data books, the [joint header optimizer](JointHeader.md)
searches every complete metadata alphabet, HCLEN choice
and legal command spelling. It solves one capacity table
per price of 16 and compares the remaining mandatory
prices against that table. Keep that search intact.
Replace its repeated per-run evaluations with the
[trimmed formulas](DeflateEarlyWidth.md).

## Refinement

[RunColumns](../RCompress/Algorithms/RunColumns.lean)
proves equality of the tariff functions for each positive
value and of the four-price function for zeros.
[OptimalArithmetic](../RCompress/Algorithms/OptimalArithmetic.lean)
preserves every completed option including its ordering.
Thus the selected metadata widths are identical.
[OptimalBatch](../RCompress/Formats/Deflate/OptimalBatch.lean)
reconstructs the winning commands, proves exact length
equality, ordinary grammar and the lower bound against
every legal complete-profile header for the data books.
[The earlier writer](DeflateArithmeticHeader.md) supplies
the command reconstruction pass. Equal-price choices
can change individual command bits.

The search uses integer price tables. Optional positive columns only
need widths 1 through 15 and long prices are at most
seven. Explicit fallback definitions outside those
arguments give equality of the total functions while
leaving the intended search on the arithmetic path.

## Cost model

[ArithmeticProfile](../RCompress/Cost/ArithmeticProfile.lean)
counts the attempted formulas and pure-long candidates.
Use 64 per positive run for the eight settings of 16
and eight settings of its direct width. Among the
4,096 mandatory configurations only those with an
available residual capacity cell request zero costs.
Charge at most one per zero position in each request,
by the previous feasibility result.

[BatchTotal](../RCompress/Cost/BatchTotal.lean) bounds
these charges by 1,298,496 for fixed data widths.
There are at most 318 positions and the end marker
ensures at least one positive position. This upper
bound is conservative. It allows 4,096 evaluations
of 317 zeros and 64 of the remaining position.
Include the original 123,840 capacity transitions and
4,096 head trials separately. The model also excludes
book preparation, grouping, reconstruction and output.

## Experimental comparisons

All [five small inputs](Data/DZProfile.csv) and the
[eleven corpus inputs](Data/DZProfileCorpus.csv)
matched the earlier [accelerated oracle](ZeroGrid.md)
in selected metadata widths and exact price. All
reparsed at the correct bit boundary and passed
Lean, GNU gzip and pigz decoding. Four corpus headers
and all five synthetic headers changed bit patterns.

On the eleven inputs the joint result was 7,285
header bits and 706,650 raw bytes. For that same
solution the original full run DP would generate
272,793,900 command options, against 997,004 arithmetic
attempts. For the empty input the corresponding counts
are 98,093,932 and 9,386. This is a comparison to
the original DP under distinct operations. The
intermediate factored zero solver already avoids many
of the original options. See its [measured components](Data/Zero.csv)
before evaluating an implementation.

The arithmetic method pays for division, bounds and
multiplication and can revisit the same zero run at
many prices. No native cycle ratio follows. It avoids
a run-length-indexed DP buffer and supports immediate
pruning for long runs. A port should consider caching
the dependence on the long-code price.

Reproduce with the [corpus setup](DynamicBooks.md)
and run

```bash
set -eo pipefail
export LC_ALL=C
lake build DZProfileStudy
lake exe DZProfileStudy .lake/dzprofile | cmp - Research/Data/DZProfile.csv
.lake/build/bin/DZProfileStudy .lake/dzprofile .research-cache/corpus/*.bin | cmp - Research/Data/DZProfileCorpus.csv
for f in .lake/dzprofile/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}"
  pigz -dc < "$f" | cmp - "${f%.gz}"
done
```
