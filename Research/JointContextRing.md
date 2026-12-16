# Context simulation in a circular parser

## Index the proof by position

The meaning of a retained label changes with the number of
earlier source bytes. The next lookup must therefore refer
to a row proved against its own coordinate's order. [ContextRing](../RCompress/Algorithms/Waves/ContextRing.lean)
maintains the relative-index history of the actual computed
rows, then uses strong induction over processed suffix length
to recover each earlier row's certificate. All observed
successors lie within the previously established [graph
horizon](DirectGraphHorizon.md).

Each step applies [the context simulation](JointContextDominance.md).
At the requested start, the final-charge condition produces
an answer for the **original** coding relation. No reinterpretation
of the price set is needed. `prices` compares this answer with
the original parser's prices. Instantiating the old order
proves full computational equality by induction on writes.

## Regression and use

[ZRecStudy](../ZRecStudy.lean) compares each final store with the baseline, including
cursor and all label cells. The 84 controls cover an empty
store, repeated wraps, a sparse graph and several widths.
There are 366 allocated cells and 1,036 retained label
occurrences, plus 110 final solutions. All replay correctly.
Reproduce [ZRec](Data/ZRec.csv) with `lake exe ZRecStudy | cmp - Research/Data/ZRec.csv`. Storage reductions are possible
only after a codec supplies a stronger certified relation.
Row-slot requirements have not changed.
