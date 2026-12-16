# Certify byte ties without solving the remaining histories

## Two certificates and an inconclusive outcome

Run the [attainment test](ZstdAnchorAttainment.md).
On success use the predicted values. On failure add
the guaranteed missing bit to the predicted summary
before translating into bytes. Compare that number
with a feasible explicit payload. If equal, emit the
explicit trace, which now has a size certificate.

[AnchorEvidence](../RCompress/Formats/Zstd/Reverse/AnchorEvidence.lean) proves either successful outcome includes a
legal assignment, its actual terminal history and a
minimum payload length over all choices with this parse.
A failure says nothing about optimality. Exact fallback
is required when preserving the parse. The prototype
recomputes summaries for clarity. A future implementation
can share the common lengths, retain the bit residue and
accumulate both offset tariffs.

## Exhaustion on binary inputs

[YGateStudy](../YGateStudy.lean) examines sources of lengths seven through eleven.
The extra bit raises the estimated byte count on 174
parses. Of 46,590 parses, the two certificates together
settle 46,492. The improved floor is exact on 46,504.
The difference is twelve parses where the floor is
attainable but explicit offsets miss it and the direct
prediction fails. Reproduce [YGate](Data/YGate.csv) with `lake exe YGateStudy | cmp - Research/Data/YGate.csv`.

This workload has short commands and many rounding
ties. Its observed rate cannot justify a fixed dispatch
policy for arbitrary workloads.
