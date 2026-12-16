# A family of bounded coding regions

## Partition only where the field bounds change

The [shape](ZstdLayoutFacts.md) and [reversed distance](ZstdCountFold.md)
give five special cases. A raw suffix stores only its literal
index. A final match stores its match class, pending run and
literal index. With multiple matches and an exceptional literal
index the literal count and run are zero. With ordinary index
zero, separate pending lengths below 33,537 from the longer
ones. The latter force the small sequence field.

For a positive literal distance j use group r=floor((j−1)/w).
The remainder takes w values. The pending run is strictly
below 4096−wr. For wr ≥ 32, the literal count is at least
max(0,4096−w(r+1)). Use this lower bound in the reversed
sequence quota. The two entropy classes need twelve positions
for nonfinal matches. [LayoutRegion](../RCompress/Formats/Zstd/Joint/LayoutRegion.lean) proves the complete region and
coordinate bounds for every positive w, including a partial
last group.

## Tests

[ZRegionStudy](../ZRegionStudy.lean) reaches all five special cases and every positive
distance group at nine widths. Each run uses 49,214 generated
shape fixtures. They obey the relaxed count and position
constraints. They are not a claim that each abstract charge
can occur on a single input. Reproduce [ZRegion](Data/ZRegion.csv) with `lake exe ZRegionStudy | cmp - Research/Data/ZRegion.csv`.

The width controls wasted slots and group lookup costs.
Smaller groups require more boundaries. A future coder may
use precomputed offsets and fixed-width arithmetic after
checking the total space for its chosen layout.
