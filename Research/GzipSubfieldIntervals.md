# Optimal descriptor reads at fixed transfer width

The exact [byte certificate](GzipExtraIndex.md)
identifies all four descriptor positions of every
subfield. Turning these positions into wide loads
requires a second optimization. Consider a positive
width w and separate freely positioned transfers
from a fixed grid of aligned blocks.

## Two optimal algorithms

[GIntervalModel](../RCompress/Formats/Gzip/GIntervalModel.lean) processes demands in increasing order. Start
a width-w interval at the first uncovered site and
skip all sites it covers. The chosen starting sites
are at least w apart. No competing interval of that
width can hit two of them. Thus every solution needs
at least as many reads as this one, even if it
could choose arbitrary start positions. The meter
fold obtains that price without first building a
list of payloads.

In [SubfieldIntervals](../RCompress/Formats/Gzip/SubfieldIntervals.lean) each site is mapped to a block by a
monotone function. The required block numbers
appear in sorted order, so keeping only changes
suffices. Every resident set witnessing the full
directory must include each of these blocks. The
proof applies to the usual floor-division map
with an arbitrary initial phase.

Both pricing folds make a single pass over
descriptors with constant state for the current
price. A valid region of r records supplies 4r
demands. Requests times w is a transfer charge.
A terminal request passing the logical end does
not grant permission to access absent bytes.
Use a bounded tail operation or account separately
for padding. The model ignores cache reuse outside
the region, coalescing and physical bus transactions.

## Workload evidence

[GIntervalStudy](../GIntervalStudy.lean) checks 6,138 demand and width combinations
over 2,097,150 comparisons. [GLineStudy](../GLineStudy.lean) checks 18,396
aligned minima over 184,836 set pairs. For the
1,536-record variable input at width 64, free
intervals need 650 requests and aligned blocks
need between 924 and 930. Doubling the width
reduces free requests to 391 but increases charged
bytes from 41,600 to 50,048. For the sparse case
both widths use 127 free requests. Maintain
frontiers separately for each layout and phase
assumption.

```bash
set -eo pipefail
lake exe GIntervalStudy | cmp - Research/Data/GInterval.csv
lake exe GIntervalStudy --oracle | cmp - Research/Data/GInterval.txt
lake exe GLineStudy | cmp - Research/Data/GLine.csv
lake exe GLineStudy --oracle | cmp - Research/Data/GLine.txt
```
