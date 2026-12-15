# Whole-execution relocation with residual credit

## Parsed execution

[RunTransfer](../RCompress/Formats/Container/RunTransfer.lean) maps each located record to the new position, changes the
parsed references by the same strictly increasing map, and runs
the original consumer. Header capture and payload bytes remain in
the record. The capture is opaque to this execution stage.
`item` uses [decoder transport](ContainerPositionTransfer.md) and
[collection transport](ContainerResourceTransfer.md). `run` carries
the equality through all transitions and `replay` provides the
relational form. `finish_eq` includes finalization, the complete
resource and note lists and residual credit, including failure.

This is a theorem about the interpretation of a parsed list.
Changed parsed references need not agree with the original captured
header or its byte count. Do not serialize that intermediate record
as if it were valid. When all referenced positions are fixed points,
only the physical location changes. That subcase supports a writer
preserving the complete original source chunks.

## Evidence and handoff

[NRunStudy](../NRunStudy.lean) compares seven fixture families at nine credit limits, ten
insertion positions, five shift amounts and two hash policies.
The runs include early references, partial resources, raw byte
dictionaries, a serialized dictionary, ordinary compressed data,
continued chunks and checksummed metadata. Of 6,300 trials, 1,150
succeed. Leaving the references unchanged while moving positions
differs from the correct transport in 220 cases. Reproduce [NRun](Data/NRun.csv)
with `lake exe NRunStudy | cmp - Research/Data/NRun.csv`.

Transport itself inspects the located records and their references.
A native writer can use the fixed-point specialization to avoid that
copy if its planner already certifies the reference limits. The
result of inserting a new record still depends on whether that
record changes the live compression channel.
