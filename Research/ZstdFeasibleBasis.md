# A joint basis for feasible price failures

## Preserve the worst direction and stay feasible

For any active triple perform the following steps in order.

1. Use [one of the copy trials](ZstdCountEvents.md) no
   larger than the original count.
2. Raise the literal count to a [right-hand ceiling](ZstdCountCeilings.md)
   or the newly available cap.
3. Reduce the pending length to a common
   [stable endpoint](ZstdPendingMerge.md). Only positions
   through i−4 can be active.

The copy count falls, the literal count grows and the
trailing run shrinks. Their three constraints remain true
at each step. [FeasibleBasis](../RCompress/Formats/Zstd/Joint/FeasibleBasis.lean) proves the combined disadvantage can
only increase. Thus any rejected price pair has a rejected
sample, while the feasibility test excludes spurious
combinations. The terminal comparison is separate.

## Reference algorithm

The first implementation tests the reduced Cartesian
product with a feasibility guard. The bounds are five
literal entries, three match counts and 73 trailing counts,
at most 1,095 slots. [ZBasisStudy](../ZBasisStudy.lean) compares all decisions on
nine horizons and 36 ordered ledger pairs. At horizon 32
the original 431,244 slots become 2,018 candidate triples
across the pairs, of which 719 are feasible. Reproduce
[ZBasis](Data/ZBasis.csv) with `lake exe ZBasisStudy | cmp - Research/Data/ZBasis.csv`.

This implementation deliberately rereads some prices.
The bounds on distinct factor positions suggest sharing
per-field work before combining them.
