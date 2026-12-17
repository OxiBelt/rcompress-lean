# A backward walk with chronological output

[BackwardsPlan](../RCompress/Algorithms/Reservation/BackwardsPlan.lean) starts with the requested ceiling v, pushes it onto the head of the result list and descends through [inverse parents](ReservationInverse.md). Arriving at zero ends the walk. Every positive value decreases, so v units of fuel suffice. The output is ready to consume from smallest to largest. Only the specification view reverses it into newest-first order.

[NOPathStudy](../Experiments/NOPathStudy.lean) checks every adjacent pair in [NOPath](Data/NOPath.csv). This step enforces memory feasibility when d > 0 and min(h,p−d) ≥ d. It does not yet check cumulative writes. Unit growth is a useful negative control for any claim of logarithmic event counts without strict slack. Reproduce with `lake exe GrowthInverseStudy NOPath | cmp - Research/Data/NOPath.csv`.
