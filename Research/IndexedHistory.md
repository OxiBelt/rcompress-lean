# Handoff · Indexed replay and retained history

## Evidence that motivated the change

The chronological list reference passed the 44 small prefix vectors.
Five of the 11 complete Canterbury files reached a 120-second limit.
Source access walks the list from its beginning, and each newly
materialized history reconstructs a growing prefix. Both are poor
matches for a random-access LZ workload. See [the original record](Corpus.md).

## Algorithm and refinement

`RCompress.LZ.appendCopy` appends to an array. For each byte read the
element at current size minus distance, then push the result. This is
valid even if the distance is shorter than the match. The source moves
as the buffer grows. `appendCopy_list` relates this operation to scalar
replay and `appendCopy_periodic` relates it to periodic reconstruction.
The latter requires a positive, available distance.

`RCompress.Zstd.runBuffer` prepends dictionary and history once per
compressed block. Carry a separate output position so the dictionary
does not shift the logical window rule. Append literal prefixes and
perform indexed copies. Drop the original history from the returned
buffer. `buffer_eq` is a simulation including failures.
`indexed_eq` proves full function equality with the original sequence
interpreter. The composed decoder now uses this refinement.

Keep the last W+1 history bytes between blocks. At exactly W bytes the
RFC-text dictionary policy still permits referring past the output.
At W+1 it does not. Simply truncating to W can therefore revive access
to dictionary content on a later block. `Related.access` and
`Related.copy` show which history observations matter.
`bounded_blocks_eq` proves arbitrary block streams have identical results
under the trimmed executor. A separate past-window bit could replace
the extra byte in a future representation.

## Cost scope

For n outputs, initial history length H and distance d in 1 through H,
`cell_bounds` counts between n(H−d+1) and nH list-cell visits for
the indexed reads of periodic replay. An array performs n source
reads (`index_exact`). For n positive and d strictly below H the
comparison is strict under this model (`cheaper_sources`). Counts
exclude the cost of building the workspace and address arithmetic,
writes, array capacity growth and possible copy-on-write operations.

`buffer_bound` bounds successful logical array length by dictionary
length plus starting history plus output credit. The frame caller
starts with empty history and trims after every block. A block
gets at most min(W,131072) output bytes. These facts bound the working
history component. Input bytes, table objects, retained result chunks
and the complete returned output have separate lifetimes. In particular,
this does not establish constant space for the whole Lean evaluator.

Future implementations can keep a logical cursor and ring with a
separate dictionary or segmented source. Preserve the first-read
availability check and the distinction between at and past the limit.
Account for physical wraparound and an overlapping source before
attempting lane loads. The [wave study](DistancePruning.md) gives two
verified schedules with different cost assumptions.

## Recheck

The same 11 level-three reference files now returned the correct bytes
within the same qualification limit. Levels 1, 9 and 19 also passed on
every complete file. A second pass after enabling trimming covered
those 44 and 11 additional 16 KiB-window vectors. This is a Lean
feasibility result. No throughput estimate or native comparison was
made.
