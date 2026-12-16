# Derive exact replacement for two supported distances

For a fixed length charge each distance d by C(d), its canonical
width plus the extra-bit count. Write L(d) = min(w,d). For two
enabled copies of the same length define the order

```
d replaces e  iff  C(d) ≤ C(e) and L(e) ≤ L(d)
```

[LearnedReplace](../RCompress/Formats/Deflate/Learned/LearnedReplace.lean) derives the first comparison by canceling the shared length
charge. The second follows from
[direct transfer saturation](../RCompress/Formats/Deflate/JointSaturation.lean)
when the history allowance reaches 2w−2. Restricting offers to
the active alphabet preserves the equivalence on enabled edges.

[JReplaceStudy](../JReplaceStudy.lean) checks the general simulation test on three codebooks
around the threshold and records errors in both directions.
Reproduce [JReplace](Data/JReplace.csv) with `lake exe JReplaceStudy | cmp - Research/Data/JReplace.csv`. The simplified order is intended
for one positive length at a single position. Below the threshold
retain the full transfer test. A cheaper code never justifies
ignoring a schedule dependency.
