# An independent specification for joint search

## Fix a workload

Supply an independent predicate on parses, a [coding relation](DirectLabels.md),
a positive direct issue width and a history ceiling. The domain
can be all parses, a bounded search graph or a particular
format policy. These choices belong to the workload and must
remain explicit in comparisons.

`Attained` in [DirectObjective](../RCompress/Algorithms/Waves/DirectObjective.lean) quantifies over the parse, a complete
code derivation, an independently selected whole-period
operand stream and an arbitrary legal partition. The price
is the pair of encoded units and the number of issues.
`Efficient` excludes every strictly better attainable pair
in the componentwise order. This definition makes no reference
to a maximal address choice or a greedy schedule. No fixed
weighted sum is needed.

A returned `Solution` stores the parse and its actual coding
tags and price. The direct tasks can be regenerated on demand.
`Real` requires that precise choice to be legal and to achieve
the quoted pair. `Answer` additionally requires global coverage
and pairwise incomparability. `Answer.exact` proves price-set
equality and `Real.execute` replays the bytes at a feasible
history. Since either coordinate distinguishes frontier points,
there are at most output length plus one when all candidates
decode to the same source.

## Small price-projection control

[PObjStudy](../PObjStudy.lean) uses a synthetic charge of one per token and a limited
family consisting of a possible initial unit-distance copy and
trailing literal bytes. It checks execution and compares the
projected antichain with a quadratic all-pairs filter. The
360 controls cover 3,750 proposed plans and 929 survivors.
The peak is 31 at output length 32. These token charges are
not a compressed bitstream size. Reproduce [PObj](Data/PObj.csv) with `lake exe PObjStudy | cmp - Research/Data/PObj.csv`.
