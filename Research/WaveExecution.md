# Executing a partition across token boundaries

## Execution contract

[WaveExecution](../RCompress/Algorithms/Waves/WaveExecution.lean) defines `Schedule` by independent partitions of the byte
operations. Each piece is nonempty, uses an allowed mode and fits
the stated width. The [numerical ancestor test](WaveSeparation.md)
must cover the piece. It says nothing about how the optimized
executor performs substitutions.

`acceptance` equates the complete executable with the conjunction
of the original token semantics, output credit and schedule legality.
The proof splits the reference byte run at each boundary and
reassembles the exact output. Missing, extra, empty and oversized
issues cannot satisfy the relation. Mode membership matters even
if an unlisted mode could produce the same bytes.

## Count optimum and limits

The lower bound on the number of issues is the ceiling of output
length divided by the largest permitted width. `tasksMin` proves
this for any common positive upper bound. If an allowed mode has
that width and 2^r covers it, `fixed` and `taskCount` attain the
lower bound for every admitted token stream. The count ignores
per-issue stage costs. The previous within-token indexed construction
can avoid forwarding when a single match is handled separately.

The proof prototype materializes the byte program and an issue
list. Each issue snapshots its own history. The list-based reference
reader retains all prior history, so packet state and circular
retention require a further refinement. The theoretical issue
count does not include token expansion, masking or residual buffers.

## Tests

[WExecStudy](../WExecStudy.lean) runs 256 six-token fixtures at nine widths, with and
without an invalid final copy and at three credit thresholds.
For each valid fixture it also tries a missing plan, missing last
issue, extra issue, zero size, too many lanes and an unauthorized
mode. At width 32 the grouped count is 444 versus 1,536 isolated
issues. Setting the stage count to zero breaks every grouped plan
at this width. At width one both counts are 10,232. Reproduce
[WExec](Data/WExec.csv) with `lake exe WExecStudy | cmp - Research/Data/WExec.csv`. The measurements are issue counts and cover
synthetic token programs only.
