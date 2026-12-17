# An interchangeable safe rejection rule

[PeriodGate](../RCompress/Formats/Brotli/Snapshots/Order/PeriodGate.lean) separates zero and oversized periods, useful periods that cannot win, and trials requiring optimization. The outside path uses no split family. The rejected path computes a bound but avoids the subset solver. A paid trial updates both accuracy and membership in the offered alternatives. A zero lower bound supplies a baseline that still skips trials after an absolute zero price.

Use an actual incumbent before rejecting on equality. A hypothetical lower price supplied as a feasible result would invalidate the argument. A stronger filter can cost extra even if it never misses an opportunity to skip a solve.

[MQGuardStudy](../Experiments/MQGuardStudy.lean) sets the price just below, at and above both the bound and the actual optimum. [MQGuard](Data/MQGuard.csv) identifies residual false positives, which are unnecessary trials and do not change correctness. Reproduce with `lake exe ScreenOffersStudy MQGuard | cmp - Research/Data/MQGuard.csv`.
