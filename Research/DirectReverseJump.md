# One backward transfer for a whole match

## Given a suffix

Take its [price and room](DirectReverseCarry.md) (P,R).
For a copy of length n, original distance d and direct width w,
put D=min(w,d) and let K be the [steady capacity](DirectPeriodJump.md).
At a feasible history c, K=min(w,d⌊c/d⌋). Let S=min(K,R).

* If n=0, return (P,R).
* If 0<n≤S, return (P,max(0,min(D,R)−n)).
* Otherwise let j=n−S−1 and return
  (P+1+⌊j/K⌋,max(0,D−(1+(j mod K)))).

The comparison to S must precede the subtraction. A zero-length
call has no right to reduce R, even if D is small.

## Derivation

The incoming paid issue at occupancy o admits f=(D−o)₊ free
bytes. If n≤S the suffix absorbs all remaining work. A saving
from the old price P is possible exactly when the incoming
issue absorbs all n and still has o+n ≤ R. This gives the
second case.

For n>S the extra charge is ⌈(n−S−f)₊/K⌉. To verify this,
when a new issue opens subtract the suffix saving from the
cost of the residual using the [positive remainder](DirectResidueShift.md).
If the incoming wave absorbs the entire copy, R<n and no
suffix saving remains. Since f≤K the same remainder law
reduces this charge by one precisely at f≥1+(j mod K).
Converting back to incoming occupancy yields the third case.
[ReverseJump](../RCompress/Algorithms/Waves/ReverseJump.lean) proves the arithmetic and `copy_value` transfers it
to the true address rule.

## Evidence and use

[DBackJumpStudy](../DBackJumpStudy.lean) compares all 124,190 transfers to reverse scans of
5,148,570 individual operands and checks 3,038,420 incoming
occupancies against the forward transfer. 78,705 cases have
different first and steady capacities. Reproduce [DBackJump](Data/DBackJump.csv)
with `lake exe DBackJumpStudy | cmp - Research/Data/DBackJump.csv`. These checks include arithmetic controls below
the mandatory cap. In encoder search use validated edges and
enforce the actual history budget. The formula has no scan
over occupancies and makes no assumption about CPU division speed.
