# Peak header storage at every directory byte

The [fused driver](ContainerFusedArchive.md)
moves directory observations into the current row
reader. A [complete-row bound](ContainerDirectoryKeys.md)
would miss the active partial row. [FusedRetention](../RCompress/Formats/Container/FusedRetention.lean) accounts
for actual pause states down to each byte of the
pointer, length and copied header.

## What is counted

Charge the logical bytes of all old headers still
awaiting a match, or all newly retained header
promises plus the current reversed copy. The
comparison cursor into an existing header views
its remaining suffix. It does not count as a
second copy. The charge excludes fixed control
and numeric fields, pointer cells, node overhead,
metadata allocation and output resources. It
assumes a port uses an index or shared view
for a comparison cursor.

Every transition preserves two inequalities.
The earlier charge can only fall. The future
charge never falls and can grow by at most one
per byte. The states separate these two quantities.
The exact peak on a successful directory is
therefore the larger of the earlier and completed
future charges, with both attained at endpoints.
For any input, including later rejection, the
charge at a reachable pause is bounded by the
larger of the initial charge and bytes supplied
to this directory consumer.

## Measured logical state

[QSpaceStudy](../QSpaceStudy.lean) checks 114 layouts, including unequal
headers, empty promises and partial copies.
It checks 295,828 valid input transitions and
888,469 steps on the altered cases. For 1,024
four-byte headers split equally, the streamed
header peak is 2,048 bytes. The corresponding
old queue plus the partial body just before
its final byte has 10,111 bytes, excluding the
outer length field. At a trailing directory the
figures are 4,096 and 12,159. These are logical
byte accounts. They do not measure process memory
or the cost of retaining prior versions of a
persistent data structure.

Replay [QSpace](Data/QSpace.csv) with `lake exe QSpaceStudy | cmp - Research/Data/QSpace.csv`.
