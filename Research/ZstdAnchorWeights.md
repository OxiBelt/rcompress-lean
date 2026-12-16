# Separate hypothetical offsets from length pricing

## Price hypothetical values first

The earlier [wire argument](SequenceWire.md) compares
successful encodings. The [anchor minimum](ZstdAnchorPrice.md)
can be unreachable, so the screen needs a result on the
abstract length transducer even when no forward offset
trace realizes the prediction.

[AnchorWeights](../RCompress/Formats/Zstd/Reverse/AnchorWeights.lean) proves by induction that two sequences of commands
with identical pairs of literal and match counts leave
identical quotient states. Even the terminal exception
agrees because the section lengths coincide. Cross-adding
the offset tariffs gives an exact equality of bit sums.
With the same number of commands all fixed charges are
equal. Monotone division by eight then preserves order.

[YDeltaStudy](../YDeltaStudy.lean) exercises ten lengths with 512 synthetic pairs
at each. All decrease in bits. Rounding masks 65
one-command changes and two two-command changes.
Reproduce [YDelta](Data/YDelta.csv) with `lake exe YDeltaStudy | cmp - Research/Data/YDelta.csv`. These are arithmetic
probes, with no implied byte history or transmitted
stream. When adapting the calculation, use the actual
bit residue before projecting a putative discount
through the last partial byte.
