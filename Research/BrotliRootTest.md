# One equality decides whether the third order wins

[MiddleScoring](../RCompress/Formats/Brotli/Snapshots/Order/MiddleScoring.lean) uses the fact that the left final width is zero. This gives feasibility before the middle search starts. The right final width four ensures a genuine size-four cutoff. Thus the adjusted credit for the third objective is B times W plus 4B+1 for B preceding groups.

Test whether the root total plus p+1 equals that credit. On success the resulting point is exactly (p+1,2). On failure the best extreme stays ahead or ties. Running this test outside the proved guard is invalid because feasibility might be absent or the point might have a different relative price.

[MTGoalStudy](../Experiments/MTGoalStudy.lean) changes the earlier groups while preserving both extreme coordinates. One construction admits the earlier interior witness. The other uses two groups on eight labels, two on five and twelve on all nine. [MTGoal](Data/MTGoal.csv) checks all terminal lengths through sixteen, recording strict acceptance only when the third query is issued. Reproduce with `lake exe RootChoiceStudy MTGoal | cmp - Research/Data/MTGoal.csv`.
