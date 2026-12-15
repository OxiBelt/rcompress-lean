# Reuse exact long prices in the complete search

The [arithmetic optimizer](DeflatePriceProfile.md) can
price all possible data-width command plans without a
length-indexed DP. Its exact metadata search can still
revisit a run for multiple prices of the same long code.
Here both approaches optimize the same objective and
choose the same metadata, including ties.

## Table schedule

Fix the width of code 16. Build eight rows by the
price of 17, each containing eight lists indexed by
the price of direct zero. Within a list retain one
[endpoint record](DeflateHeaderEndpoints.md) for each
maximal zero run. A column query looks up the list,
reconstructs each requested price of 18 and sums.
Propagate absence if any constituent run cannot
be transmitted. Reuse the positive-width and capacity
computations from the earlier algorithm.

[ResponseTable](../RCompress/Algorithms/ResponseTable.lean)
shows that a cell returns the same optional value.
[EndpointSearch](../RCompress/Algorithms/EndpointSearch.lean)
substitutes it inside the residual-capacity test.
[PairedHeader](../RCompress/Formats/Deflate/PairedHeader.lean)
proves equality of the entire resulting header and raw
stream with the uncached arithmetic writer. It inherits
the header optimum over every complete metadata
assignment for the given data books.

## Bound

[PairSchedule](../RCompress/Cost/PairSchedule.lean)
charges one request for each disabled price and one
extra for each necessary evaluation at seven under the
[one-exception test](DeflateOneException.md). For
fixed short prices there are at most 159 requests on
a length-318 vector, including the extra call. If a run
starts at zero, charge two positions per request with
one leading credit. Nonzero positions cover separators.
An extra request needs at least 139 consecutive zeros
and fits well within that allowance.

Over all 512 triples there are at most 81,408 requests.
These are calls to the arithmetic minimizer, each
involving up to seven attempts. Table access, additions
and all metadata capacity transitions are separate costs.
The prototype holds 64 lists for one setting of 16
at a time and spends storage proportional to zero runs.

## Evidence

The [five synthetic cases](Data/DZPair.csv) gave 5,632
endpoint calls. The lopsided example accounted for all
512 extra calls. On the [eleven corpus cases](Data/DZPairCorpus.csv)
there were 76,800 endpoint calls, all at the disabled
price. Arithmetic attempts across both positive and zero
groups dropped from 997,004 to 218,432. The model adds
547,536 constituent table reads at reachable choices.
It also charges for building rows which might never be
requested. On kennedy.xls.bin there is only one zero run.
Use the per-input counts to compare the extra allocation
against repeated evaluation. No cost weights are assumed.

The two implementations emitted identical bits on every
case. GNU gzip and pigz independently recovered the
originals. Reproduce with [the corpus](DynamicBooks.md).

```bash
set -eo pipefail
export LC_ALL=C
lake build DZPairStudy
lake exe DZPairStudy .lake/dzpair | cmp - Research/Data/DZPair.csv
.lake/build/bin/DZPairStudy .lake/dzpair .research-cache/corpus/*.bin | cmp - Research/Data/DZPairCorpus.csv
for f in .lake/dzpair/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}"
  pigz -dc < "$f" | cmp - "${f%.gz}"
done
```

A port with enough temporary storage can instead sum
the responses once, retaining only the aggregate
price function for each pair. Such a function needs
to represent failure as well as numerical values.
