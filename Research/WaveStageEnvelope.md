# Where additional stages stop reducing issue count

## From allocation to a necessary price

For the menu with maximum depth R and width W = 2^R, consider
a string of n distance-one operations. Every interval in a valid
partition has length at most 2^j at its chosen depth j. The
[capacity formula](WaveStagePotential.md) therefore gives

    issues(s) ≥ max(ceil(n/W), n − B(R,s))

when the sum of stage counts is s. This is a property of the
independent schedule relation, without reference to a choice of
cuts by the dynamic program.

## Sharp location of the knee

Write n = qW + t with 0 ≤ t < W and let l(t) be the smallest
nonnegative exponent with 2^l(t) ≥ t. At S = qR+l(t) the
[base layout](WaveCapacity.md) reaches the issue floor. [StageEnvelope](../RCompress/Algorithms/Waves/StageEnvelope.lean)
shows that for s < S, even the maximum capacity at that floor
falls short. If s < qR, completing the full groups would strictly
increase the bonus. Otherwise the remaining exponent is below
l(t) and cannot cover the residual width. The case R = 0 has
no positive useful budget.

The lower count drops strictly with every increase through S.
For a partial tail, the final drop can be smaller than a full
doubling would suggest. At width 32 and length 37 the final drop
is one. At length 40 it is four. Do not extrapolate the last
slope from a full group.

## Evidence

[WEnvStudy](../WEnvStudy.lean) asks the certified general planner for each unit-distance
frontier. For every budget up to S it compares the best observed
issue count against the lower formula and checks strict descent.
The finite comparison in [WEnv](Data/WEnv.csv) tests the conjectured attainment
direction independently of the lower proof. Reproduce with `lake exe WEnvStudy | cmp - Research/Data/WEnv.csv`.
The numerical calculation is constant-sized for bounded word
parameters, but the general dynamic program still analyzes the
whole operation list.
