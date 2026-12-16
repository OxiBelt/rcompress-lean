# Count subproblem transitions independently of lookup

The parent with remaining set S makes |S| child requests.
Duplicating the subset collection with a new first key doubles
the old sum and adds one for each former subset. Induction
gives 2 × requests = n × 2^n. [ProbeCellCount](../RCompress/Algorithms/Waves/ProbeCellCount.lean) also handles n = 0 without
negative exponents.

A single association lookup can inspect every cell in the
preceding layer. [JStateCostStudy](../JStateCostStudy.lean) materializes just the keys in their
actual table order and replays each lookup while counting equality
tests. The payloads are irrelevant to the search and are replaced
by empty lists. Reproduce [JStateCost](Data/JStateCost.csv) with `lake exe JStateCostStudy | cmp - Research/Data/JStateCost.csv`.

At ten edges 5,120 child requests take 464,450 equality tests.
Each list comparison can inspect up to n individual coordinates.
This explains why reducing the state count alone is insufficient.
The counting model does not measure branch or cache costs.
