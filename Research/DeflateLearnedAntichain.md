# Assign comparable matches to a width-sensitive key

Let j be the symbol for distance w−1 when w > 1. Let E(j)
denote the extra count. Define

```
near(w) = min(j+1,14+E(j))    for w > 1
near(1) = 0
slots(w) = min(27,near(w)+1)
```

Use the [gap-aware price rank](DeflateDistanceOrdinal.md).
The missing price is at most six, so a price no greater than
15+E(j) has rank strictly below 14+E(j). For a near match
take the minimum of its symbol number and price rank. For a
far match replace the symbol number by near(w).

The two ranks strictly increase on incomparable near matches
in distance order. The near key lies below the far symbol
cutoff, and the same strict inequality holds for a near and
an incomparable far match. [LearnedAntichain](../RCompress/Formats/Deflate/Learned/LearnedAntichain.lean) proves the resulting key
bound and that collisions are always comparable.

[JAntichainStudy](../JAntichainStudy.lean) checks all pairs of supported band endpoints at selected
widths. Reproduce [JAntichain](Data/JAntichain.csv) with `lake exe JAntichainStudy | cmp - Research/Data/JAntichain.csv`. Assigning a key is a first
reduction. Different keys can still dominate one another.
