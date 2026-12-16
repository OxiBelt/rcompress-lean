# Signed worst-case header differences

## Keep savings available to other fields

Price a replacement x against y by the maximum of the signed
difference F(x+p)−F(y+p) for 0 ≤ p ≤ h. The [one-sided
argument](ZstdHeaderHorizons.md) makes the worst value
attainable on a list of at most four positions. [HeaderMargins](../RCompress/Formats/Zstd/Joint/HeaderMargins.lean) tracks
the winning position alongside its signed value and derives
the exact comparison with arbitrary committed prices.
The scan takes one evaluation per retained point. No value
of h changes this bound for the two concrete headers.

It matters that the maximum can be negative. A replacement
which always saves eight header bits can afford up to eight
extra bits elsewhere. Truncating the difference at zero would
throw away that opportunity. A future fixed-width design can
reserve the small signed range established by the two finite
fee tables and check addition with the committed cost.

## Attainment test

[ZMarginStudy](../ZMarginStudy.lean) forms explicit lists of differences through each
horizon and checks both the exhaustive maximum and the
returned witness. The 2,592 cases produce 549 negative,
1,034 zero and 1,009 positive maxima. For 622 comparisons
the first chosen winning position is above zero. The
largest observed absolute sequence margin is 49 bits.
Reproduce [ZMargin](Data/ZMargin.csv) with `lake exe ZMarginStudy | cmp - Research/Data/ZMargin.csv`. Independent worst cases can
be added exactly on a Cartesian product of admitted counts.
With correlated counts this remains an upper bound and
may fail to be attainable jointly.
