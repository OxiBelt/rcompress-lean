# Direct emission from the packed peak frontier

## Contract

[PeakPlanner](../RCompress/Formats/Container/PeakPlanner.lean) supplies two independent observation levels. A candidate must
have a real single-gap emission. A price challenger need only arise
in the isolated [full-file observation](ContainerArchiveProfileOrder.md).
`eligible` proves membership in the optimized frontier exactly when
the candidate exists and no observed triple strictly dominates its
cost. Keep equal-cost locations. There is no aggregate score.

For a candidate tied to its *original* source, `selected` proves
the direct renderer returns the selected bytes, the layout
inspector accepts, the file size matches, and the reported index
availability is the end of the inserted directory. Its span is
shortest at the given gap. `packetCost` equates the variable-byte
coordinate with the minimum sufficient bound at every possible
packet cut of a successful execution. Availability does not imply
early acceptance of resource semantics or checksum success.

The source contains writable pieces and no pre-existing footer or
directory. Absolute references can have application consequences.
The planner establishes structural admissibility. Validate resource
semantics or impose a source profile preserving those references
before accepting a rewritten archive.

## Work and evidence

The charged bound `charges` is linear in the number of source
chunks and directory entries. It separates activation comparisons,
two pressure updates per source row, ordered comparisons and
cursor advances. It leaves the cost of constructing the underlying
objects and computing their metadata explicit. The executable
planner retains linear lists. Render only after selection.

[MPlanStudy](../MPlanStudy.lean) compares the cutoff decisions with an all-pairs oracle
and checks coverage of all 273 admissible placements. All 127
retained wires are emitted, extracted, and compared with actual
packet pressure. For the middle workload 170 bytes and an index
available at byte 28 cost a peak of 136. Paying one more file
byte and waiting until byte 162 lowers the peak to 131. [MPlan](Data/MPlan.csv)
keeps separate workload frontiers. Reproduce with `lake exe MPlanStudy | cmp - Research/Data/MPlan.csv`.
