# Minimize weighted assignment over every injection

[OrderedMinimum](../RCompress/Formats/Zstd/Catalogue/Allocation/OrderedMinimum.lean) removes the highest weight and cheapest offer after the preceding exchange. The remaining assignment is admissible for the smaller instance. Induction supplies the optimal tail, and nonnegative weights justify discarding more expensive unused offers. Zero-frequency sources and equal widths are allowed. A source-specific eligibility constraint would invalidate the general exchange.

[NJOptStudy](../Experiments/NJOptStudy.lean) considers three independent source weights from zero through twelve in decreasing order and offers from three through eight slots. [NJOpt](Data/NJOpt.csv) compares all injections directly. Its maximum excess is per pool. The proof is independent of these enumeration limits. Reproduce with `lake exe AllocationCostStudy NJOpt | cmp - Research/Data/NJOpt.csv`.
