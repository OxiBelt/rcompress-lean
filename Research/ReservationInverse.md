# Invert both memory limits

[MinimumOrigin](../RCompress/Algorithms/Reservation/MinimumOrigin.lean) considers a new reservation y after x at first demand x+1. Given positive denominator d and live and peak numerators h and p, require yd ≤ h(x+1) and (x+y)d ≤ p(x+1). The second rearranges to yd−d ≤ (p−d)(x+1) when p > d. For h > 0 and p > d the least x is

    max(floor((yd−1)/h), floor((yd−d−1)/(p−d))).

Subtractions saturate at zero. This is the exact memory test even at y = 0. Growth x < y and cumulative writes are separate obligations. The formula needs neither a previous table nor a stored price.

[NOParentStudy](../Experiments/NOParentStudy.lean) compares both tests directly in [NOParent](Data/NOParent.csv), including values beside the threshold. Of the sampled targets the held term alone wins 14,802 times, the peak term alone 10,896 times and both agree 1,950 times. Include both tests in a port. Reproduce with `lake exe GrowthInverseStudy NOParent | cmp - Research/Data/NOParent.csv`.
