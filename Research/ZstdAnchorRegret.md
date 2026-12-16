# Construct a linear prediction deficit

## Make two adjacent copies force the same distance

Cycle through distances 16, 15, 14 and 13. For each
distance use sixteen preceding literals on the first
copy and zero on the second. The first request is new
to the history. The second can use neither a stored
duplicate nor the first distance minus one. Both
must be explicit. The independent prediction assumes
that a duplicate can be present on the second copy.

All four explicit values have logarithm four, while
value one has logarithm zero. At these codes the
regular state-update charges agree. The final exception
also cancels. The difference is exactly sixteen bits per
cycle. [AnchorRegret](../RCompress/Formats/Zstd/Reverse/AnchorRegret.lean) proves the value list is forced by splitting
realizations at the cycle boundary. The actual endpoint
is (13,13,14), while the auxiliary anchor is (13,14,15).
It accounts for both the initial and subsequent cycles.

## Limits

[YCycleStudy](../YCycleStudy.lean) checks all forward assignments for 15 lengths
through 64 cycles. The single realization at 512
commands costs 4,603 bits against a prediction of
3,579. Reproduce [YCycle](Data/YCycle.csv) with `lake exe YCycleStudy | cmp - Research/Data/YCycle.csv`. The unbounded
statement concerns abstract requests. A legal block
has a finite length limit. Avoid an additive-error
assumption when retaining or rejecting parses.
