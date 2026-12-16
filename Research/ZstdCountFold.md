# Reverse the long distances

## Two directions in one field

The [source constraint](ZstdLayoutFacts.md) bounds the sum of
position i, literal count L and three times sequence count C.
For C positive the sequence index is an ordinary distance j.
If j<128 store it directly. Otherwise it can only come from
the second threshold, hence C+j=32,512. Write h=floor(i/3).
Then L+3(h−j) ≤ 131,072−3×32,512 = 33,536. Store 128+h−j
in the second region. The two branches have disjoint ranges
and both invert given i.

For any known lower bound z ≤ L, the resulting slot is below
129+floor(max(0,33536−z)/3). When L exceeds 33,536 the
second region is impossible. [CountFold](../RCompress/Formats/Zstd/Joint/CountFold.lean) proves all three claims.
It also proves that a positive literal index t forces
L+t ≤ 4,096, with equality whenever t>32. A distance bucket
will therefore bound L on both sides.

## Counter grid

[ZFoldKeyStudy](../ZFoldKeyStudy.lean) checks every positive sequence count fitting each of
fifteen literal counts and three positions per count. In
1,624,758 contexts, 484,550 use the large-distance branch.
At L=0 the maximal folded slot is 11,306. At L=33,536 the
largest slot is 128. One more literal removes every long
distance. Reproduce [ZFoldKey](Data/ZFoldKey.csv) with `lake exe ZFoldKeyStudy | cmp - Research/Data/ZFoldKey.csv`.

The field folds indices of the [concrete header meter](ZstdExactKeys.md).
They are distances in a cost function, unrelated to LZ copy
distances. Changing the header thresholds or maximum block
length invalidates the derived constants.
