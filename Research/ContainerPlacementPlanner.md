# An exact directory-placement planner for Shared Brotli

[PlacementPlanner](../RCompress/Formats/Container/PlacementPlanner.lean)
returns every efficient directory position for a fixed source
under three coordinates. Each query measures complete file
length, maximum inter-chunk unmatched header bytes and bytes
needed to receive the directory. The file includes the footer
with its optional total omitted. No fixed preference between
these objectives is built into selection.

## Correctness contract

Start from writable pieces with no directory or final footer.
`Materialized` uses the independent single-gap constructor and
observes the actual encoded prefix, complete file and queue.
`Optimal` admits exactly those observations for which no
admissible candidate is at least as good everywhere and
strictly better somewhere. `choices` proves both directions
of the correspondence with the optimized output.

The input candidate vector is finite. For any admitted row,
restrict it to all rows no worse in each coordinate. A
minimum of the sum of the three coordinates inside this set
must survive. A strict dominator would have smaller sum in
the same set. This is the existence proof `represents`.
The sum is not the selection objective.

The theorem `certified` connects a retained record's direct
rendering to the full-file inspector and to the estimated
byte length. No admissible spelling of the directory at
the same split is shorter. The file-level comparison fixes
the original chunks, placement family and footer policy.
It does not range over arbitrary reencodings of payloads.
A structurally valid placement may still invalidate a
continuation or an absolute dictionary reference. Restrict
the candidate domain before selecting when such dependencies
are present. An omitted position could become efficient in
a restricted domain.

## Handoff

1. Collect original addresses once. Derive release information
   and solve all lengths in [one sweep](ContainerAllPlacements.md).
2. Combine those answers with the [two metadata scans](ContainerPlacementCursor.md).
   Retain the original end-relative index through all filters.
3. Split by the sign of the difference of the header weights.
   Use [both oriented scans](ContainerPlacementWings.md) so
   each side competes against the other. Preserve ties.
4. Select a surviving record using the particular caller's
   workload constraints. Render from that *same immutable*
   source and the retained span. Never accept an unverified
   cached record and a different input. Emit only one final
   directory, then its footer. Resource correctness still
   needs the normal semantic checks.

For m listed rows and n source chunks, the solver has at
most 33m+n+34 measured merge and threshold comparisons.
The two-list filter adds at most 2n queue-head tests,
n+1 admissions and 5(n+1) key comparison slots. The
theorem `charges` keeps these costs separate. The bound
excludes initial parsing, extracting and copying bytes,
array construction, width arithmetic, final output and
resource execution. The planner needs linear auxiliary
storage for the tables, events, views and surviving rows.
These are logical records. The claims give no native timing
or peak allocator estimate.

## Eight independent frontiers

[TPlanStudy](../TPlanStudy.lean) starts with 368 cuts. Of
335 structurally admitted cuts, 161 survived. Every retained
file compared byte-for-byte with the individual constructor,
passed full extraction and agreed with a reference trailing
directory on resource contents, visibility and metadata
kinds and fields. Absolute locations can change.

| Workload | Admitted | Retained | File bytes | Smallest queue |
| --- | ---: | ---: | ---: | ---: |
| One resource | 2 | 1 | 22 | 4 |
| Short | 17 | 16 | 238–250 | 32 |
| Full | 33 | 17 | 505–520 | 64 |
| Dense | 129 | 65 | 2,032–2,047 | 256 |
| Tagged | 33 | 17 | 793–813 | 112 |
| Padded | 97 | 25 | 3,611–3,613 | 96 |
| Ambiguous extent | 3 | 1 | 135 | 4 |
| Repeat | 21 | 19 | 16,387–16,409 | 40 |

The file and queue minima in a row can belong to different
positions. The [full vectors](Data/TPlan.csv) retain all three
coordinates per position. Replay with
`lake exe TPlanStudy | cmp - Research/Data/TPlan.csv`.
