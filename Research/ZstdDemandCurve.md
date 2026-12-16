# Exactly which records need the fourth token

## Enumerate the obstruction directly

Choose the middle distance b. Choose both outside
distances independently from the alphabet with b removed.
The two outside values may agree. Give this fully bound
triple the identity link. This list is duplicate-free for
distinct input distances, and its length is D(D−1)².

[DemandCurve](../RCompress/Formats/Zstd/Reverse/DemandCurve.lean) proves the list is a permutation of the records in
the [full catalog](ZstdDemandAlphabet.md) with minimum
token count above three. The [attainment criterion](ZstdShortestDemand.md)
establishes both impossibility at three tokens and
sufficiency at four. For four distances the residual
count 36 explains the original breadth-first observation
without extrapolating from finite data.

## Further observations

[YCountStudy](../YCountStudy.lean) counts shortest witnesses at each depth for
alphabet sizes zero through fourteen. At eight distances
the exact counts from depth zero to four are 1, 24, 408,
1,704 and 392. The one-token count 3D and the two-token
count 6D²+3D agree with the grid. These latter two
formulas are observations here. Reproduce [YCount](Data/YCount.csv) with
`lake exe YCountStudy | cmp - Research/Data/YCount.csv`. The result concerns distinct requirement sets,
not compression ratio or a bound on token paths.
