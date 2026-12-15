# Route directory and padding bytes before assembly

Ordinarily the [chunk scanner](ContainerChunkFeed.md)
collects the entire payload before deciding its
kind. [PayloadDispatch](../RCompress/Formats/Container/PayloadDispatch.lean) handles two frequent special cases
during byte receipt while retaining ordinary
parsing for other types.

## Dispatch

A zero-length body immediately means padding.
If a first byte exists and is zero, keep a
counter and fail at the first nonzero byte.
For the directory type, reject a duplicate and
enter the [directory consumer](ContainerDirectoryFeed.md).
Pass the exact physical offset and pending
observations. A successful directory returns
its new comparison state. Other payloads are
collected in reverse order for the independent
piece parser. This last path still uses an
active encoded body buffer.

The dispatch theorem compares with the existing
parser followed by the same action interpretation
on every byte list. The segment specialization
bounds how many bytes the action can inspect.
It handles the empty body separately from a
terminal padding byte. The row path retains
unmatched headers, and the caller must still
perform order, closing and resource-state checks.
The directory action alone is not evidence of a
complete valid archive.

## Costs and evidence

A pending zero run adds one count instead of
the payload list. Scanning the zeros still takes
one transition per byte. A directory can release
matching rows as they arrive. The ordinary path
does not gain the same memory saving.

[QBodyStudy](../QBodyStudy.lean) enumerates the seven-byte alphabet through
length four and adds targeted padding, directory,
footer and resource cases. Across four incoming
comparison states it makes 11,244 checks, 1,371
of which complete successfully. The result and
actual tail match the independent specification.
There are 2,501 cases stopping before the
declared boundary. In the long padding cases the
counter checks 65,536 bytes or stops at an altered
position. Replay [QBody](Data/QBody.csv) with `lake exe QBodyStudy | cmp - Research/Data/QBody.csv`.
