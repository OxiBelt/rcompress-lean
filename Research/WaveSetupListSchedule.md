# Balancing symmetric setup regret

## A second linear rule

On symmetric endpoint weights use the classical list scheduling
rule. Put each next weight on the lighter endpoint, breaking
ties toward the first. The Lean recursion processes the tail
first and stores the decisions back in occurrence order.
For historical background see Graham,
[Bounds for Certain Multiprocessing Anomalies](https://doi.org/10.1002/j.1538-7305.1966.tb01709.x)
and the [Bell Labs publication record](https://www.nokia.com/bell-labs/publications-and-media/publications/bounds-for-certain-multiprocessing-anomalies/).
The application here treats endpoint regrets as loads and
proves the assignment contract independently.

Let S be total weight and M the largest weight. The absolute
difference of loads never exceeds M. A new assignment either
decreases the difference or makes it at most the added weight.
Twice the peak is therefore at most S+M. Every mask incurs at
least S/2 and at least M, proving the factor 3/2.
`sharpRatio` in [SetupListSchedule](../RCompress/Algorithms/Waves/SetupListSchedule.lean) checks a tight list example. The ratio
is stated as an integer inequality that also covers zero cost.

## Hybrid and checks

Try both the [greedy digit rule](WaveSetupApproximation.md)
and this schedule and take the better peak. `combine` proves
the ratio and the additive greedy guarantee simultaneously.
A complete weight system therefore retains its exact optimum.
Both passes and the comparison require linear arithmetic work.
Retained masks are linear in the number of copies. Computing
or maintaining suffix sums for classification is separate.
These bounds are specific to symmetric endpoint penalties.

[WLightStudy](../WLightStudy.lean) enumerates systems of length through six with weights
zero through four and compares against the exact minimax solver.
The hybrid wins or ties the two individual methods on every
system. It matches the optimum on 17,999 of 19,531 cases.
It misses 1,532. List scheduling alone hits the nonzero 3/2
ratio on 119 systems. Reproduce [WLight](Data/WLight.csv) with `lake exe WLightStudy | cmp - Research/Data/WLight.csv`. Keep the
exact oracle for evaluating changes to the job order.
