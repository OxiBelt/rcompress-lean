# The largest Cartesian row

## A sharp bound for the product formula

Do not maximize the [three factors](ZstdResidualSpace.md)
independently across positions. The literal index always
has at most 4,097 possibilities. Write q=floor(i/3) and
t=15(n+1)+1. The sequence count contributes at most q+2.
The block constraint i+n ≤ 131,072 gives t+45q ≤ 1,966,096.

[ResidualMaximum](../RCompress/Formats/Zstd/Joint/ResidualMaximum.lean) maximizes the remaining integer product t(q+2) at
q=21,845. A unit decrease of q can buy at most 45 more
choices of t. Before the peak, 45(q+2) ≤ 983,070. At and
after the peak t ≤ 983,071 ≤ 45 × 21,847. Splitting the
proof there gives the exact bound of 21,477,152,137.
The preceding grid point is smaller by one in this quadratic
envelope.

For both literal meters at i=65,535 and n=65,537 all three
product bounds coincide. The maximum is 87,991,892,305,289,
strictly above 2⁴⁶ and below 2⁴⁷. This is an exact maximum
of the **independent-field product**, without asserting
simultaneous reachability of all those states.

[ZVolumeStudy](../ZVolumeStudy.lean) scans all positions of twelve block lengths under
each source class, 934,290 rows total. Reproduce [ZVolume](Data/ZVolume.csv) with
`lake exe ZVolumeStudy | cmp - Research/Data/ZVolume.csv`. A mixed-radix design can recover two bits over fixed
fields. A larger reduction requires using correlations
inside the token stream.
