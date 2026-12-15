# A bounded alternative to exact prefix training

## Sparse deployment

[The independent leaf search](PrefixBidDepth.md)
requires a positive histogram and at least two active
leaves. [SparseBid](../RCompress/Prefix/SparseBid.lean)
removes zeros, builds a complete bounded book and
restores the omitted positions. Use the original
empty or singleton convention when necessary.
[BidQuality](../RCompress/Prefix/BidQuality.lean)
projects **any** applicable competing widths onto the
observed symbols and proves an additive price error
of at most M−1, truncated at zero, where M is the
maximum observed count. No assumptions on frequency
ordering or external probabilities are required.

[BidBooks](../RCompress/Formats/Deflate/BidBooks.lean)
covers DEFLATE's two depth-15 alphabets with the same
transmitted counts as strict training.
[BidCharge](../RCompress/Cost/BidCharge.lean) adds
both margins. The new bit cost is at least that of
ordinary package-merge and at most this combined
margin above it. These comparisons include all payload
extras. The trees can change header costs in either
direction.

[BidWriter](../RCompress/Formats/Deflate/BidWriter.lean)
proves ordinary stream validity with an arbitrary
verified complete header writer. A separate comparison
computes both header and payload totals and emits a
minimum-byte final block among the two book pairs.
This comparison needs both training procedures. A
standalone approximate writer can avoid exact training
at the expense of the stated margin.

## Costs and outcome

The reported leaf probes equal the bisection passes
times active symbols, with zero on empty or singleton
groups. Each probe is a shared price test with
independent leaf operations. Additional operations
include the histogram, tie pass, fill, scatter,
header solver, actual emission and any exact fallback.
The experiments use the [exact metadata algorithm](ZeroGrid.md).
They do not establish a throughput improvement.

The [five small inputs](Data/PNear.csv) matched the
strict costs. On the [eleven corpus files](Data/PNearCorpus.csv)
the alternative charged 48,455 leaf probes and
5,660,951 payload bits against 5,645,851. Eight
headers shortened and header bits in aggregate fell
from 7,285 to 7,191. This was insufficient. Raw bytes
rose from 706,650 to 708,529. The largest observed
increase was 1,269 bytes on plrabn12.txt.bin.
The combined writer kept exact training everywhere on
this corpus. Only xargs.1.bin tied in byte length.

These results argue against enabling the replacement
for a size objective on these workloads. They leave open
whether bounded parallel depth calculations are useful
on platforms where the exact merge sequence is costly.
Large worst-case margins deserve explicit counterexamples.

Reproduce using [the original inputs](DynamicBooks.md).
Both alternative and combined streams were read in Lean.
GNU gzip and pigz also recovered every standalone
alternative stream.

```bash
set -eo pipefail
export LC_ALL=C
lake build PNearStudy
lake exe PNearStudy .lake/pnear | cmp - Research/Data/PNear.csv
.lake/build/bin/PNearStudy .lake/pnear .research-cache/corpus/*.bin | cmp - Research/Data/PNearCorpus.csv
for f in .lake/pnear/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}"
  pigz -dc < "$f" | cmp - "${f%.gz}"
done
```
