# Exact simultaneous repeat-demand budgets

## Pointwise minimum is simultaneous

The [resource lower bounds](ZstdDemandMinimum.md)
and the [short constructor](ZstdDemandSynthesis.md) agree
in every coordinate. For any structurally eligible record,
a witness under budgets m copies, t tokens and n bytes
exists exactly when all three coordinate minima fit.
[ShortestDemand](../RCompress/Formats/Zstd/Reverse/ShortestDemand.lean) proves this equivalence without selecting resource
weights.

No record needs more than three copies, four tokens
and ten output bytes. The identity tag with fields
(1,2,1) needs all three budgets. More generally, the
only records violating a three-token allowance have
three fixed slots, identity linkage and unequal adjacent
neighbors. This conclusion is about reverse symbolic
constraints. It does not assert availability of all
required prefix histories for a given data set.

## Explicit product control

[YLengthStudy](../YLengthStudy.lean) generates all tagged paths through length four
over distances one and two, length-three matches and
one literal symbol. There are 3,421 live assignments.
It checks 220 resource triples for each of the 69
record targets against those candidates. All 15,180
queries agree, with 2,112 positive cases.
Reproduce [YLength](Data/YLength.csv) with `lake exe YLengthStudy | cmp - Research/Data/YLength.csv`. Longer matches would
not lower any of these three costs.
