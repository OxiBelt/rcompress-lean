# Verify the complete width-four data books

[NibbleBooks](../RCompress/Formats/Deflate/Coupled/NibbleBooks.lean) uses the vector index formula and a scaled Kraft sum.
For the 15 supplied literals and end marker, each leaf uses
2,048 of 32,768 slots. All other literal and length indices
are unavailable. The lone distance entry has zero width.
A copy token has no spelling in these books.

Membership is a pair of inequalities. Validate the source
range before subtracting the origin. The vector length stays
257 even if the highest supported literal is much smaller.
[KNHeadStudy](../KNHeadStudy.lean) reads the serialized tree, checks the split at 257
and compares every literal to the interval predicate. The
table [KNHead](Data/KNHead.csv) records active counts and Kraft occupancy. Reproduce with `lake exe KNHeadStudy | cmp - Research/Data/KNHead.csv`.
