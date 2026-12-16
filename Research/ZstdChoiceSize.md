# Joint optimality over forward assignments

## An independently specified objective

Start with a token path in the stated domain, use the
original forward assignment relation on the requested
distances, retag the grouped sequences, and measure the
actual emitted length. Allow any legal decoder readdressing
and issue partition for the original distances. This
definition contains no reference to the reverse compiler
or to its pricing recurrence.

[ChoiceSize](../RCompress/Formats/Zstd/Reverse/ChoiceSize.lean) uses [the two-way spelling theorem](ZstdChoiceComplete.md)
to establish both coverage and feasibility of the scaled
answer. The earlier [monotone price projection](../RCompress/Algorithms/Waves/PriceProjection.lean)
then recovers the exact frontier on section bytes and
issues. Each query fixes its entering repeat state.
Terminal repeats are recovered, but are not an objective
or a fixed constraint in this result.

## Controls

[YPriceStudy](../YPriceStudy.lean) enumerates each forward assignment and prices it
by actual serialization, using the direct planner on the
canonical rewrite. Across 54 settings it compares 1,830
spelling costs and 57 efficient points. All sets agree.
Reproduce [YPrice](Data/YPrice.csv) with `lake exe YPriceStudy | cmp - Research/Data/YPrice.csv`. The separate next control
will remove even the canonical rewrite choice from the
oracle computation.
