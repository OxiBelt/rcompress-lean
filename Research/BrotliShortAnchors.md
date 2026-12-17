# Exact lexicographic priorities with small coefficients

[AnchorCriteria](../RCompress/Formats/Brotli/Snapshots/Order/AnchorCriteria.lean) defines a left optimum minimizing total width then prior width, and a right optimum with reversed priorities. The left expression equals 5S − w, so a one-unit change in S beats every possible shift of w. At equal S, increasing w reduces P. The right expression similarly breaks P ties by minimizing w. Both can be evaluated using nonnegative weights.

Base four admits exact ties across distinct primary objectives. For example, (P,w) = (4,0) and (1,4) tie under 4P + 3w although the former has smaller total width. Conversely (1,4) and (2,0) tie under 4P + w. The small base-five constructions depend on w ≤ 4 and must be revisited if the support grows past 16.

[MPAnchorsStudy](../Experiments/MPAnchorsStudy.lean) checks independent tuple comparisons both within the intended domain and up to width six to expose the boundary. See [MPAnchors](Data/MPAnchors.csv). Reproduce with `lake exe TailGeometryStudy MPAnchors | cmp - Research/Data/MPAnchors.csv`.
