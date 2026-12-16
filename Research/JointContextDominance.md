# A parser interface for unequal coding states

## Relax one fixed comparison

The earlier [filtered parser](DirectFilteredTable.md) compares
coding charges at equal state. A codec can prove extra
comparisons. At a position i supply a preorder on witnesses.
It must include the original comparison. For two related
viable rows at a successor, every offer at the earlier token
from the worse side must have an offer from the better side
whose resulting records are related at i. At completion an
allowed final charge must have a no-worse charge, including
the direct replay price.

[ContextDominance](../RCompress/Algorithms/Waves/ContextDominance.lean) packages these hypotheses in `Relax`. Its `step` theorem
first replaces an edge using the existing selector over a common
successor. That substitution is included by the first condition.
Then simulate the edge using the surviving successor. The order
can change with coordinate because only these adjacent relations
are composed. `recover` converts terminal coverage into a full
joint answer with concrete witnesses.

## Regression check

`baseline` re-establishes the interface with the old order at
positive width. [ZRuleStudy](../ZRuleStudy.lean) applies the step to independently
prepared rows, checking exact list equality with the existing
selector step and price membership after closure. The 352
positions retain 688 records. Reproduce [ZRule](Data/ZRule.csv) with `lake exe ZRuleStudy | cmp - Research/Data/ZRule.csv`.
This is a check on the interface itself. Search reductions
depend on a stronger proved implementation such as the
[pending literal order](ZstdPendingOrder.md).
