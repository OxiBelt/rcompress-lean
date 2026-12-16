# Spend the low-price Kraft budget

## Capacity in depth-fifteen slots

A positive width w uses 2^(15−w) slots in the
prefix tree. Suppose the distance charges one through
five all occur. Their code widths are bounded above by
one through five respectively. The corresponding
minimum usage is 16,384 + 8,192 + 4,096 + 2,048 +
1,024 = 31,744 slots.

Only the first four distance symbols have zero extra
width. Five different charges need different symbols.
Shortening at least one of the proposed widths adds
at least 1,024 slots. [DistanceCapacity](../RCompress/Formats/Deflate/Learned/DistanceCapacity.lean) proves these counting
and arithmetic statements independently of any
particular histogram. The depth-15 budget is 32,768.

[JSlotsStudy](../JSlotsStudy.lean) sweeps the 120 positive profiles bounded by
one through five and excludes the case in which every width equals
its charge. Among the remaining 119 choices,
widths 1, 2, 3, 4, 4 alone fit. Reproduce [JSlots](Data/JSlots.csv)
with `lake exe JSlotsStudy | cmp - Research/Data/JSlots.csv`. This small check isolates an obstruction.
The application to arbitrary valid books uses their
separate prefix-capacity theorem.
