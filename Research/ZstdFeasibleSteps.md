# Preserve the smaller relation through a copy

## First copy near the origin

For a literal extension, add one to both l and p. A live
triple remains live and the all-literal completion maps to
the old all-literal completion. For a match of length n,
send (l,c,p) to (l,c+1,0). The old sequence count has room
because n ≥ 3. The new terminal case (i,0,i) maps to
(i,1,0), which is active exactly when there was enough
earlier history. Positive copy distance and availability
give i>0. Thus the old status test is present when needed.

[FeasibleSteps](../RCompress/Formats/Zstd/Joint/FeasibleSteps.lean) uses these maps, the delayed entropy simulation and the
compact fee shift to prove preservation of the [new
order](ZstdFeasiblePrices.md). A cross-status comparison in
a small row never has to justify an illegal first copy.

## Tests on the prior workload

[ZShapeLawStudy](../ZShapeLawStudy.lean) checks the same 2,777 predecessor comparisons as
[the earlier sweep](ZstdPriceDominance.md). There are now
1,550 successes including 909 literal extensions and 641
copy extensions. The 97 newly accepted transfers all
survive. Reproduce [ZShapeLaw](Data/ZShapeLaw.csv) with `lake exe ZShapeLawStudy | cmp - Research/Data/ZShapeLaw.csv`. The direct test
still has cubic slot growth. These counts qualify its
logical behavior only.
