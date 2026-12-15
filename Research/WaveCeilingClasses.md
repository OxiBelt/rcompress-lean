# History classes of one match

## The quotient

For width bound w and copy length n, replace each distance by its
minimum with w **for scheduling only**. Denote the resulting vector
at history limit c by V(c). Assume d > 0 and c ≥ d. Put

    s = min(w,n)
    K = floor(max(s−1,0)/d)+1
    U = 0 if s ≤ d, otherwise Kd
    L(c) = d min(K,floor(c/d)).

[CeilingClasses](../RCompress/Algorithms/Waves/CeilingClasses.lean) proves that L(c) is the least admissible cap with the same
view. For a finite exclusive stop, the upper endpoint of the class
is stop if c ≥ U, and otherwise the smaller of stop and
(⌊c/d⌋+1)d. `interval` proves both directions including widths
zero and one. `same` and `spectrum` identify the quotient with
the K distinct positive multiples of d up to Kd.

## Why a crossed multiple matters

Once U is reached the [clipping threshold](WaveShortcutLimit.md)
already proves stability. Below it, take i = ⌊c/d⌋d. Then i < s,
so lane i exists and lies below w. Its old distance is i.
The next multiple enables the extra hop at this very lane.
The new distance stays strictly above i even after clipping.
Thus equality cannot skip any unsaturated step.

Implement this classification with one integer quotient per
distinct active distance and a bound on the effective length.
The partition captures exactly the inputs to a width-limited
scheduler. Distinct inputs can still have identical legal plans
or prices. The key alone is insufficient for byte execution.

## Evidence

[WClassStudy](../WClassStudy.lean) ranges over thirteen widths, thirteen distances, lengths
1 through 24 and all ordered cap pairs from d through 36.
3,221,556 of 3,707,184 pairs have equal vectors. The grid hits
7,432 classes in aggregate. The study checks pairwise equality,
interval membership, keys and class counts. Reproduce [WClass](Data/WClass.csv)
with `lake exe WClassStudy | cmp - Research/Data/WClass.csv`.
