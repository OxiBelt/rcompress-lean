# A weighted query with a width-only probe bound

## One constrained decision

Fix a nonnegative mode fee, target budget and upper bound on
history. This is one way to query a workload. The [full history
frontier](WaveHistorySweep.md) remains available when a scalar
budget would lose relevant alternatives.

[ShortcutPlan](../RCompress/Algorithms/Waves/ShortcutPlan.lean) sets the lower index to R, the mandatory distance. Its
highest index is the minimum of the externally allowed history,
max(R,2w−2) and R+max(w−1,0). Every feasible price can be
realized at or below this highest index by using the representative
of its class. `truncate` proves that claim for the independent
family. `result` proves minimality after the [interval search](WaveCeilingSearch.md).
If the lower index exceeds the upper index, the search returns
the unsuccessful sentinel with no probes.

The integer interval contains at most max(1,w) real positions.
The number of full weighted decisions is at most
⌈log₂(max(1,w)+1)⌉. An interval computation costs one visit per
token and a decision may revisit all bytes. A final schedule
reconstruction pass is additional. This query assumes the
source has already passed preflight. Clamp the externally
allowed history to the applicable format window.

## Controls

[WDecideStudy](../WDecideStudy.lean) tests six parses, six widths, nine outer limits and
fourteen budgets with a nonmonotone fee as a function of stage
count. The reference compares full schedule costs on a dense
range and caches that range across the budgets. Of 4,536
answers, 2,202 are feasible. There are 5,290 actual decision
probes and a maximum of six. The 34,580 reference positions
count candidate caps per query, including reuse. Reproduce
[WDecide](Data/WDecide.csv) with `lake exe WDecideStudy | cmp - Research/Data/WDecide.csv`. The comparison addresses correctness and
the size of the decision search. It gives no elapsed-time ratio.
