# All alignment prices in one descriptor pass

Use the [aligned block cost](GzipSubfieldIntervals.md)
at width w > 0. Repeating an entire record pass w
times computes all phases but repeats work on every
descriptor. Two different outputs permit smaller
algorithms.

## Total only

[GPhaseModel](../RCompress/Formats/Gzip/GPhaseModel.lean) observes that a gap g between consecutive
required bytes changes lines in exactly min(w,g)
phases. A nonempty list pays w for the first site
plus these capped gaps. Each descriptor contributes
three internal unit gaps. A payload of length d
before the next descriptor contributes min(w,d+1).
The final payload does not contribute. The fold
uses constant price state and one visit per record.

## Full vector

[GTurnModel](../RCompress/Formats/Gzip/GTurnModel.lean) groups sorted sites while consecutive gaps
are at most w. Within a group the touched blocks
are consecutive at every phase. A group's charge
is therefore one plus the difference of the line
numbers at its endpoints. Record the initial charge
at phase zero and changes +1 and −1 where the last
and first endpoints respectively roll over.
An event at w is outside the queried array. A
prefix sum of this signed table produces the prices.
The proof `all_prices` compares every entry against
the direct aligned specification.

For g groups and r records, g ≤ r and the region
contains at least 4r+w(g−1) bytes using natural
subtraction. There are three attempted updates per
group, one descriptor scan and w output entries.
Account for initialization and the final pass even
when few events occur. If only the mean is needed,
avoid the array.

## Sharp alignment penalty

[AlignedSubfields](../RCompress/Formats/Gzip/AlignedSubfields.lean) proves that k freely placed intervals require
between k and 2k aligned blocks at each phase. Their
summed aligned cost lies between wk and (2w−1)k.
A legal two-record region spanning exactly w bytes
for 8 ≤ w < 65,536 attains both upper ratios.
It needs one free interval but two aligned blocks
at phase one.

The variable layout at w = 64 needs 153 groups and
459 update attempts for 1,536 descriptors. The phase
sum is 59,363. At width 128 there is only one group.
The direct vector oracle checks 49,140 cases and
319,410 phase prices. Use the optional comparison
mode for the independent full rescan.

```bash
set -eo pipefail
lake exe GPhaseStudy | cmp - Research/Data/GPhase.csv
lake exe GPhaseStudy --oracle | cmp - Research/Data/GPhase.txt
lake exe GTurnStudy | cmp - Research/Data/GTurn.csv
lake exe GTurnStudy --oracle | cmp - Research/Data/GTurn.txt
lake exe GTurnStudy --compare | cmp - Research/Data/GTurn.csv
lake exe GRatioStudy | cmp - Research/Data/GRatio.csv
```
