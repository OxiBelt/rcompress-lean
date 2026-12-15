# Issue clipping with physical fee recovery

## Clipping alone is insufficient

To enforce b pending bytes, replace mode (w,r) by
(min(w,b+1),r). This imposes exactly the [lane restriction](WaveIssueLatency.md).
Two different modes can now coincide. Worse, applying an
externally supplied price function to a width never advertised
by the machine changes the optimization problem.

For each narrowed mode take the minimum fee over all original
modes mapped to it and store a witness. `collision` in [DelayMenu](../RCompress/Algorithms/Waves/DelayMenu.lean)
uses widths 8 and 16, one forwarding stage, b=3 and the price
32−width. Charging the artificial width 4 gives 28. Restoring
the width-16 source costs 16.

## Equivalence

`down` maps any real plan under the bound to a narrowed one
at no greater cost. `up` restores each artificial mode to its
selected source, preserves all task lengths and bills exactly
the narrowed price. `exact` proves feasibility against the
sink-count observation, including arbitrary independent lane
rewrites. This does not preserve every more expensive physical
variant. It suffices for nonnegative scalar fees and existence
below a fee ceiling. A partially ordered price may require
several representatives per collision.

The specification filters the menu on each lookup. Cache a
table of representatives when repeating decisions. Duplicate
narrowed options remain in the list, so the partition oracle
can enumerate identical tasks more than once.

## Controls

[WMenuStudy](../WMenuStudy.lean) narrows three modes on short mixed examples and tests
240 cap and lag cases. All minimum prices agree with filtering
the real oracle. The naive fee calculation misses 120.
All 76,890 transformed plan occurrences replay at the stated
price in the original menu. Reproduce [WMenu](Data/WMenu.csv) with `lake exe WMenuStudy | cmp - Research/Data/WMenu.csv`.
