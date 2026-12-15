# A direct history query in token time

## Price the family

For a valid parse and positive direct width w, require enough
history for the original addresses. Every legal independent
spelling transports its tasks to the maximal program. The
[direct greedy theorem](DirectGreedy.md) gives the least
possible issue count on that program, which is itself a member
of the family. Therefore one [token scan](DirectTokenJump.md)
computes the exact minimum over all spellings and schedules.

[DirectPolicy](../RCompress/Algorithms/Waves/DirectPolicy.lean) proves this equality at the decision level. Replace
the weighted solver with this scalar test in the [interval
search](WaveCeilingSearch.md). The answer and the number of
schedule probes are unchanged. `probes` bounds that number
by 1+⌊log₂ w⌋. With T original tokens this is O(T log(w+1))
arithmetic work, including an intersection scan for each
pivot. It does not count parsing, emitting bytes, retaining a
nonreplayable input or the arithmetic cost of large integers.
Use this shortcut only on a preflighted source and direct,
uniformly charged modes.

## Controls

[DPolicyStudy](../DPolicyStudy.lean) enumerates actual demand and all direct schedule
lengths under eight outer ceilings, then compares the minimum
history under eight issue budgets. 33,280 oracle pairs support
3,072 decisions, of which 2,000 are feasible. The 3,218 price
probes perform 3,959 token transfers versus 11,802 byte visits.
These totals exclude token scans used by the common interval
search and oracle setup. Reproduce [DPolicy](Data/DPolicy.csv) with `lake exe DPolicyStudy | cmp - Research/Data/DPolicy.csv`.
