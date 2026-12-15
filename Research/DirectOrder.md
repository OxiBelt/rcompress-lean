# Exact continuation order for direct carries

## Dominance for all futures

Compare two [carries](DirectCarry.md) lexicographically, first
by already charged issues and then by used lanes. A step
preserves this comparison. In the delicate case the state
with fewer issues opens one while its rival has free capacity.
If their issue counts tie afterwards the new occupancy is one
and cannot exceed the rival's occupancy. `Better.offer` also
permits a weakly higher capacity on the better side.

[CarryOrder](../RCompress/Algorithms/Waves/CarryOrder.lean) proves preservation on every common suffix. Adding one
to the issue count commutes with scanning. Hence among states
with equal charge the future penalty is at most one issue,
even after an arbitrarily long mixed continuation.

## Necessity

If a has already paid more, use the empty continuation. If
the charges tie and a uses more lanes than b, give both
w−b.used literals. They fit the remaining space in b, while
a must open another wave. `distinguish` reduces the universal
comparison to these short literal tests. `order_iff` gives
necessity and sufficiency. In particular all w occupancies
at equal charge are distinguishable when arbitrary literal
suffixes are possible. A representation identifying unequal
occupancies can lose an optimum. This observation applies
to an exact online state quotient. It does not rule out
pruning when competing states have additional cost differences
or when the future parse is constrained.

## Controls

[DOrderStudy](../DOrderStudy.lean) enumerates occupancy pairs through width 128 on twelve
width controls. Literal suffixes distinguish all 21,768 unequal
pairs out of 22,049. In 220,490 mixed cases, 11,149 give a
strict cost advantage in each direction. Reproduce [DOrder](Data/DOrder.csv)
with `lake exe DOrderStudy | cmp - Research/Data/DOrder.csv`. This is a comparison of future scan values.
Its use as an optimal scheduling rule needs the partition
proof as well.
