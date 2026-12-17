# Construct every physical slot from one index

[IndexedSeed](../RCompress/Algorithms/Seeds/IndexedSeed.lean) treats the destination index as the independent work unit. For each of w slots, compare i with min(w,n). Read source[max(0,n−w)+i] when inside and emit zero otherwise. The checked address is strictly below n. Full reuse bypasses tabulation. There are no cross-slot value dependencies and the cursor is computed once.

A future vectorized implementation can group the live prefix and zero tail into two spans without changing the chosen slots. An immutable array of the right length can be passed through if ownership permits. Distinguish safe final-index generation from physical claims about allocation and lowering of array tabulation.

[NEForgeStudy](../Experiments/NEForgeStudy.lean) checks the indexed array against the physical baseline even on the reuse branch. [NEForge](Data/NEForge.csv) bills source reads only on actual generation paths. Reproduce with `lake exe SeedStartStudy NEForge | cmp - Research/Data/NEForge.csv`.
