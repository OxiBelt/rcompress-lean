# Which uniform partitions fit five bytes

## An exact cutoff for this family

[LayoutCatalog](../RCompress/Formats/Zstd/Joint/LayoutCatalog.lean) checks the [total reserved volume](ZstdGroupSpace.md)
at every width one through 4,096 by kernel reduction. For
larger widths the first full group already contributes
555,761,664 times the width. Thus all positive widths fit
exactly when they are at most 134. There must be at least
36 groups, and widths 133 and 134 both attain that bound.
Every member reserves at least 1,055,327,391,012 addresses.
This is specific to equal-width grouping with a full final
rectangle and five special regions.

## Selection depends on the cost of division

[ZCatalogStudy](../ZCatalogStudy.lean) evaluates all 4,096 widths and records the first
140 plus larger powers of two. The measured non-dominated
points on region count and reserved volume include width
133 with 36 groups and 708,352,000 spare values, and width
128 with 37 groups and 2,615,054,320 spare. Width 134 loses
to 133 on these two coordinates. The 89 surviving width
settings remain alternatives. The volume and cutoff
theorems are independent of that experimental filter.

Reproduce [ZCatalog](Data/ZCatalog.csv) with `lake exe ZCatalogStudy | cmp - Research/Data/ZCatalog.csv`. The width-128 candidate is
convenient to index using shifts and masks. Full unpacking
still needs divisions by other field extents. Fewer groups
can reduce table storage and comparisons but does not
necessarily shorten a balanced search.
