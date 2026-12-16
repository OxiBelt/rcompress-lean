# Bound the recursive rank frontier

Every rank lies between zero and the length of the order. Two
retained entries cannot have the same peak, since their sums
would make them comparable. [ProbeRankRecursion](../RCompress/Algorithms/Waves/ProbeRankRecursion.lean) injects the retained peaks into
the integers from zero to k. It also proves the full recursive
solver correct by induction on the number of remaining keys.

To reproduce the trade-off, name three predicates A, B and C.
Use ten samples enabling A and C, ten enabling B and C, and one
sample each enabling only A or only B. A then B gives peak two
and sum 33. C first settles twenty samples but leaves a last
hit at rank three, giving sum 25. Neither dominates.

[JRecStudy](../JRecStudy.lean) compares the recursion with exhaustive order frontiers,
including this family and empty workloads. Reproduce [JRec](Data/JRec.csv)
with `lake exe JRecStudy | cmp - Research/Data/JRec.csv`. Keeping only one peak or sum minimum can discard
a valid efficient solution. The recursion still revisits the
same remaining set in different orders.
