# Bound the actual stored payload

## Quote before choosing an offset trace

Generate the usual sequence groups with predicted
offset values. The lengths remain valid for the
predefined entropy tables on a legal block, even when
the offset transitions themselves are impossible.
[AnchorPayload](../RCompress/Formats/Zstd/Reverse/AnchorPayload.lean) shows that the quotient price of those groups
and the stored literal section is a lower bound on
the actual writer. It also proves the explicit encoding
gives an upper bound for every other assignment.

For a [normal parse](ZstdAnchorAdjacency.md) starting
with different first two slots, emitting the predicted
values is legal and realizes the quote. This observation
separates arithmetic on hypothetical groups from permission
to put them on the wire.

## What rounding hides

[YPlateStudy](../YPlateStudy.lean) examines all binary-input parses through source
length ten. Of 416 parses missing the anchor bit count,
350 still have an assignment reaching the predicted byte
count. In 66 cases the discrepancy survives rounding.
For 14,609 of all 14,801 parses even the explicit price
equals the lower bound. Reproduce [YPlate](Data/YPlate.csv) with `lake exe YPlateStudy | cmp - Research/Data/YPlate.csv`.

Independent checks remain necessary if a policy requires
the output repeat state. The writer's literal and sequence
choices are held fixed throughout this comparison.
