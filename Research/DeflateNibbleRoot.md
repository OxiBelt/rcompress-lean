# Why the middle byte must be read first

[NibbleRoot](../RCompress/Formats/Deflate/Coupled/NibbleRoot.lean) uses two collision arguments. At origin 11 the path must
observe 7 to distinguish 12 and 8 to distinguish 19. At origin
150 the path must observe 8 to distinguish 151 and 9 to
distinguish 154. The first index is shared by both paths.
Their intersection is exactly 8.

This proof does not assume any particular implementation of
the second decision. Any deterministic function must agree
on identical observations. [KNLowerStudy](../KNLowerStudy.lean) groups by root value and
tests whether any single remaining observation can distinguish
all members of each group. [KNLower](Data/KNLower.csv) explains a misleading
heuristic. Offset 7 creates 66 buckets and 55 singletons,
yet one ambiguous group cannot be resolved in one more read. Reproduce with `lake exe KNLowerStudy | cmp - Research/Data/KNLower.csv`.
