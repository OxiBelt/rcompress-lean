# Sharp greedy error on incomplete weights

## Order matters

Apply the [direct digit selection](WaveSetupBalance.md) to weights
with no completeness assumption. Define G as the maximum of
(w−1−S)₊, where S is the sum after the weight w. This is the
largest amount by which that particular greedy decoder
undershoots a target in [0,total]. A failed inclusion of w
either leaves a target within the suffix or takes every suffix
weight, leaving at most w−1−S. An inclusion reduces to a
suffix problem. For sharpness, lift the maximizing suffix
target by w or take the local target w−1.

[SetupApproximation](../RCompress/Algorithms/Waves/SetupApproximation.lean) proves both sides. G=0 exactly when the stated order is
complete for this algorithm. It does not characterize which
sums some other assignment could attain. The midpoint mask
has worst regret at most ⌈total/2⌉+G. Only the target shortfall
bound is asserted sharp for every system.

## Rejected universal rule

For the order [1,q,q], q positive, target q accepts the first
one and then refuses both q weights. The larger endpoint has
loss 2q. Selecting exactly one q for the first coordinate gives
the optimum q+1. `biased` proves these assertions for all q.
The ratio approaches two. Reordering must preserve the mapping
back to original token occurrences.

[WSpaceBoundStudy](../WSpaceBoundStudy.lean) enumerates all systems of length through five with
weights zero through four. Among 3,906 systems only 446 have
zero greedy deficit in the given order. All 41,016 target tests
matched the stated maximum per system. The balanced answer missed
the optimum in 912 systems and attained its additive upper bound
in 1,035. Reproduce [WSpaceBound](Data/WSpaceBound.csv) with `lake exe WSpaceBoundStudy | cmp - Research/Data/WSpaceBound.csv`.
