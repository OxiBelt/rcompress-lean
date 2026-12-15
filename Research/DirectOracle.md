# An exact four-way product oracle

## Independent construction

Generate every [legal parse](../RCompress/Oracle/Paths.lean)
using the full literal and copy selector, including overlaps and
an initial history. Enumerate [complete coding derivations](DirectLabels.md)
and retain each final price. In parallel enumerate every
[operand spelling and partition](WaveRebaseOracle.md) for the
same tokens. Take their Cartesian product. Remove duplicate
prices and run a quadratic all-pairs dominance test.

[DirectOracle](../RCompress/Algorithms/Waves/DirectOracle.lean) proves `full` and `result` for any supplied list
exactly describing the desired parse domain. `exact` applies
them to unrestricted expansion and `compare` makes any
independently certified [answer](DirectObjective.md)
interchangeable at the level of price membership. This oracle
uses neither the greedy schedule nor a suffix transfer.
It can grow exponentially in several independent dimensions.
Use it on short cases or on deliberately restricted domains.

## Controls

[POracleStudy](../POracleStudy.lean) uses a synthetic two-state coding relation with
alternative copy tags, state-dependent literal prices and a
terminal-state rejection. The grid covers every binary input
through five bytes with preset [0,1,0,1], three widths and
five history limits. The independent comparison replaces
operand and schedule enumeration with one backward price per
admitted coding alternative. All 945 price sets agree.
34,811 product records and 2,196 projected prices reduce to
1,062 efficient pairs. 102 frontiers have multiple points.
Reproduce [POracle](Data/POracle.csv) with `lake exe POracleStudy | cmp - Research/Data/POracle.csv`. This tariff tests context
handling and has no asserted bitstream interpretation.
