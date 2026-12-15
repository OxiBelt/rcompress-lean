# Walking every distinct history class

## Event traversal

Begin at the mandatory distance R. If R exceeds the ceiling,
there are no programs. Otherwise emit R and compute the
[intersection](WaveCeilingIntervals.md) at R. Restart at its
exclusive upper endpoint. Stop on the high sentinel. The
implementation in [HistoryEvents](../RCompress/Algorithms/Waves/HistoryEvents.lean) includes a guard ensuring progress
even without preflight.

The next point is aligned because its lower endpoint cannot be
smaller. A key overlapping the old interval would have to give
both signatures there, contradicting exactness of the boundary.
`keys_iff` characterizes membership by being the first index of a
class. `represents` and `distinct` prove total coverage and absence
of repeated views. `demand_key` ensures the emitted value is the
maximum actual address of its own program.

An implementation can stream the keys. For K classes and T tokens,
the direct implementation has K scans of T tokens for bounds,
plus the work of evaluating the candidate streams. It need not
allocate a bitset indexed by the format window. The Lean list
collector materializes K keys and uses structural recursion.

## Evidence and transfer

[WKeysStudy](../WKeysStudy.lean) uses the high ceiling 2³²−1 as a numeric stress case,
independent of any one wire format. The empty-copy, unit-distance,
mixed and widely spaced families cover widths up to 128. All 90
cases agree with detecting transitions from actual lists through
the earlier sufficient ceiling and checking the final signature
at the high limit. The 768 emitted keys replace 3,578 positions
on that denser reference grid. Reproduce [WKeys](Data/WKeys.csv) with `lake exe WKeysStudy | cmp - Research/Data/WKeys.csv`.
Keep the original window and length validations before running
the process, even if a small class list is expected.
