# Check three complete price formulations

## Independent evaluation order

Generate the [anchor prediction](ZstdAnchorPrice.md)
forward, materialize its values into tagged tokens, and
run the original delayed length fold. [DeferredBaseline](../RCompress/Formats/Zstd/Reverse/DeferredBaseline.lean) proves
that this evaluation agrees with both the direct
quotient and the [exchange equation](ZstdDeferredEquation.md).
It needs no valid assignment to compute the prediction.
The proof separately compares it to every realizable
assignment.

[UBaselineStudy](../UBaselineStudy.lean) uses six possible pairs of literal status and
distance, lengths up to four requests and three starting
histories. On these syntactic examples the largest
gap is five bits. The scan's success condition agrees
exactly with attaining the predicted scaled cost.
Reproduce [UBaseline](Data/UBaseline.csv) with `lake exe UBaselineStudy | cmp - Research/Data/UBaseline.csv`. The [cycle example](ZstdAnchorRegret.md)
already rules out using this finite maximum as a global
error limit.

The materialized computation is a useful differential
baseline. It still builds an entire tag list and relies
on a full parse. The reverse planner instead needs a
constant amount of offset state per active continuation.
