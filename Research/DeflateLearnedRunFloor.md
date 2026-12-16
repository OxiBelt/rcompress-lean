# Combine seed and lane lower bounds

Write s = 1 for an emitted seed or 0 for an external seed.
Let N = 70+s. At positive width w and copy count k define

```
F(k,w) = max(s+10k, ⌈(N+9k(w−1))/w⌉)
```

The first term counts mandatory starts. The second accounts
for the [unavailable lanes](DeflateLearnedRunLanes.md) in each
copy and includes every literal. [LearnedRunFloor](../RCompress/Formats/Deflate/Learned/LearnedRunFloor.lean) proves both are lower
bounds on every schedule in the physical relation. Together
they need not coincide with the cost of a particular order.

[JLongFloorStudy](../JLongFloorStudy.lean) checks the closed form against direct testing of the two
integer inequalities. At width four with a preset the first bound
is strictly larger for two copy counts, and the second wins for
the other six. Reproduce [JLongFloor](Data/JLongFloor.csv) with `lake exe JLongFloorStudy | cmp - Research/Data/JLongFloor.csv`. Attainability requires
a construction that can exploit the last issue of each copy.
