# A resumable boundary engine with bounded state

## Packet interface

[BoundaryEngine](../RCompress/Algorithms/Waves/BoundaryEngine.lean) stores a capped position count, the
[circular predecessor bank](WaveCompactRings.md) and one
[relative reach](WaveBoundaryScan.md) per menu entry.
The current operation supplies the first jump. The bank
produces the other requested levels. The new reach of each
mode becomes its allowed maximum issue length for this prefix.

`checkAt` characterizes the complete state after any prefix
of a valid operation stream. `regroup` proves equality under
arbitrary packet partitions and `finish` gives the exact
mode columns. The absolute index and full input used in the
invariant are absent from the implementation state.

The theorem `bounded` needs no input validity. Ring cell
count, logical payload, capped relative count, order and bounds
of the reach vector are preserved even when an invalid operation
arrives. This property does not turn the boundary routine into
an admission test. Call the [token preflight](WaveByteProgram.md)
when accepting a fresh source. A zero-width menu can have no
positive-length schedule.

## Evidence and transfer

[WStateStudy](../WStateStudy.lean) tests seven dyadic configurations on three valid
patterns and one deliberately invalid pattern. Every valid
prefix is compared with the global equations. Packet tests
split at every endpoint with empty pieces around both fragments.
There are 6,132 per-mode comparisons and 2,072 cuts. Reproduce
[WState](Data/WState.csv) with `lake exe WStateStudy | cmp - Research/Data/WState.csv`. The split experiment checks sizes and the
relative counter. The proof equates the entire folded state.

A future implementation should treat the emitted jump vector as
scratch, reuse storage after the endpoint updates, and count
cursors, widths, the active price history and reconstruction
records separately. The bounded state here solves the constraint
calculation only.
