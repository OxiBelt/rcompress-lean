# Which cumulative counts can a ranking query reach?

## Domain geometry

Use the notation of the [joint census](ZstdClasses.md).
The original budget B is 254 or 127. After j child choices the
spent internal-node budget is s and the remainder is b=B−s.
A cell x answers the number of paths preceding the proposed
population x. At a node with parent population p it need only
be asked for `0 ≤ x ≤ min(2p,b)`. This applies both to the
rank and to the inverse search midpoint.

Write L(0,x)=0 and
`L(j+1,x) = ceil(x/2) + L(j,ceil(x/2))`.
The least possible earlier total is L(j,x) because each population
can at most double. The largest is `P(j)=2^(j+1)−2` by leaving all
prefixes open. [ProfileReach](../RCompress/Prefix/ProfileReach.lean)
proves that there are no holes. A prefix able to offer x exists
exactly if x is at most `2^(j+1)` and the earlier total is in
`[L(j,x), P(j)]`. For the constructive direction choose the last
parent at its minimum until the preceding levels would exceed
P(j−1), then fill all earlier levels and assign the excess to
that parent.

[ProfileSlice](../RCompress/Prefix/ProfileSlice.lean) converts
this to a contiguous budget interval for each positive x.

```text
max(x,B−P(j)) ≤ b ≤ B−L(j,x)
```

Subtractions in this formula saturate at zero. For x>0 any
admitted prefix can consume x and finish with zeros. These are
the potential population queries across legal prefixes. A
particular inverse search need not probe every candidate.
[SliceRange](../RCompress/Prefix/SliceRange.lean) proves the
reachable price fits 36 or 32 bits by embedding the child
interval in the count at the root.

## Terminal arithmetic

At x=0 or 1 the price equals x. In the final decision every
child has one terminal continuation. One level earlier the
price is the sum of `1 + min(2i,b−i)` through i=x−1.
Set `h=min(x,1+floor(b/3))`, `t=x−h`. The rising part sums to
a square, and the descending part is an arithmetic series.

```text
price = h² + t × (2(b−h)+3−t) / 2
```

[SliceTail](../RCompress/Prefix/SliceTail.lean) proves the
integer formula including the transition. The doubled expression
avoids rounding an intermediate mean. The remaining eight rows
cover positive nontrivial x through the smaller of 128 and
`2^(j+1)`. Store each interval with direct index b minus its
lower endpoint. The [layout](../RCompress/Prefix/SliceLayout.lean)
clips unreachable ordinals before casting to fixed-width cells.
[SliceCode](../RCompress/Prefix/SliceCode.lean) proves that
queries stay in the legal domain and that rank, inverse and
row reconstruction agree with the original recurrence.

## Tradeoffs

[SliceSize](../RCompress/Cost/SliceSize.lean) counts the
allocated cells, including 374 directory positions per table
even for empty bands. Compare against a seven-byte direct
signature. Treat the two families separately.

| Metric | All | Direct weights |
| --- | ---: | ---: |
| Stored cumulative values | 25,615 | 9,870 |
| Densely packed payload bits | 922,140 | 315,840 |
| Keys to break even, dense payload only | 46,107 | 13,160 |
| Bytes with whole-byte cells and 374 two-byte offsets | 128,823 | 40,228 |
| Keys to break even, whole-byte layout | 64,412 | 13,410 |

Whole-byte costs use five or four bytes per cell and per key,
two bytes per starting cell index, implicit length and arithmetic
lower endpoints. All offsets fit because the largest cell count
is below 65,536. This is an abstract layout. The executable uses
nested arrays and `BitVec` elements with runtime overhead. If a
port aligns individual keys to eight bytes, even the nominal
36-bit saving over a 56-bit key can disappear. The prototype
projects from the [large cache](ZstdIndexedCounts.md), so the
smaller storage applies *after* setup.

Run `lake exe ZSliceStudy` to reproduce the
[interval data](Data/ZSlice.csv). All 56,360 nontrivial full
and 17,125 nontrivial direct cell queries agree with the original
lookup including the two computed rows. For each family, check
2,008 ranks against both implementations and the first unused
ordinal against rejection. The last column prices a hypothetical
variable field per band using the observed maximum for that
band. The sums are 446,382 and 158,333 bits, excluding directories.
That motivates further study of offset and width metadata.
