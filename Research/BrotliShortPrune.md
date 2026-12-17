# Skip tests for exact physical minimization

[ShortFrontier](../RCompress/Formats/Brotli/Snapshots/Order/ShortFrontier.lean) prices the inferred point directly. If it would tie or lose, keep the cheaper extreme. Otherwise solve once for minimum P subject to w ≤ 2. When a hidden competitor exists, its w is two. The constrained order has no larger w or P, so it also covers the competitor in (P,S). If no qualifying order exists, the two extremes already suffice and a third result cannot harm the minimum.

This distinction means the third request needs neither an existence oracle nor a separate rejection path. One search supplies a valid minimum whenever no qualified competitor matters. Price and compare actual outputs at every stage. A hypothetical point alone cannot be returned.

[MPSelectStudy](../Experiments/MPSelectStudy.lean) tests all 32,767 nonempty subsets of fifteen abstract points under fifteen price settings. [MPSelect](Data/MPSelect.csv) distinguishes attempted and useful third requests. These abstract families cover the logic independently of realizability as compressed pages. Reproduce with `lake exe TailGeometryStudy MPSelect | cmp - Research/Data/MPSelect.csv`.
