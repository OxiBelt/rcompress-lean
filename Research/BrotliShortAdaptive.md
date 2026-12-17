# Exact adaptive optimization and policy invariance

[PrunedOrders](../RCompress/Formats/Brotli/Snapshots/Order/PrunedOrders.lean) splits the proof by the exact operational trace. Each branch proves membership in the permutation language and comparison to an arbitrary rival. The single branch uses the no-improvement test. The pair branch uses the missing-point lower bound. The triple branch uses the conditional witness. These cases allow changes to the representation of a search bank without changing the request logic.

Invariance concerns the same deterministic solver. Other solvers satisfying the family contract can tie differently while remaining optimal. The schedule still performs row analysis and price comparisons in addition to searches. A policy that avoids all tables can retain those control costs.

[MPFastStudy](../Experiments/MPFastStudy.lean) runs a scan-only policy and an alternative cost profile with space for a grid. [MPFast](Data/MPFast.csv) includes the direct exhaustive minimum and number of compared orders. Reproduce with `lake exe TailSearchStudy MPFast | cmp - Research/Data/MPFast.csv`.
