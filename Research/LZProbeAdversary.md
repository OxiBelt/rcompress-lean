# Force the cost of one wrong first decision

Follow the path on the all-false input. If it tests occupancy,
changing just that bit to true must still force the test, by
applying transcript agreement in reverse. A true header then
requires all individual predicates, so the excess is H.

Otherwise the all-false path tests every edge. Switch on the
[last new key](LZProbeLast.md). All those edge tests remain
necessary on the new path by causality. A positive edge forces
some observation of the shared bit, which is actually false.
The excess is nA. [ProbeAdversary](../RCompress/Algorithms/Waves/ProbeAdversary.lean) formalizes both cases for arbitrary
depth and repeated questions.

[JMinimaxStudy](../JMinimaxStudy.lean) considers strategies that prefetch varying prefixes, then
choose a branch according to the observed answers. It verifies
their outputs before comparing maxima. Reproduce [JMinimax](Data/JMinimax.csv) with
`lake exe JMinimaxStudy | cmp - Research/Data/JMinimax.csv`. The general theorem is a lower bound. It does not say
singleton assignments achieve the whole worst case of every
possible tree.
