# Certify reduced planning against the complete oracle

## Restore actual wire objectives

The [internal answer](ZstdPriceAnswer.md) has a
normal token witness at each price. Recover these tokens
and project their actual payload sizes and issue counts.
A second Pareto pass removes any new ties introduced
by rounding. [PricePlanner](../RCompress/Formats/Zstd/Reverse/PricePlanner.lean) proves equality with both the
unreduced answer and the independent product oracle
at full match depth.

[IPlannerStudy](../IPlannerStudy.lean) exhausts binary strings through length seven
at three issue widths. It checks every price against
the 328,235-product oracle and directly replays all
765 surviving block choices after competition with
plain blocks. Reproduce [IPlanner](Data/IPlanner.csv) with `lake exe IPlannerStudy | cmp - Research/Data/IPlanner.csv`.
Every physical block in this particular sweep is plain,
which is why compressed frame witnesses are needed
in a separate experiment.
