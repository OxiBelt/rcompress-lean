# Which bytes must a subfield index read?

A caller of the [structured extra reader](GzipExtraWriter.md)
may need the list of identifiers and lengths without
owning every payload. [GIndexModel](../RCompress/Formats/Gzip/GIndexModel.lean) checks the array region
and decodes a four-byte descriptor at each boundary.
It validates the second identifier byte and advertised
payload length, advances past the data and folds an
arbitrary descriptor consumer. Length exhaustion
and the complete independent parser give the same
success condition.

## Exact byte probes

For r records the successful path inspects 4r bytes
and skips exactly the payload mass. On any region
of length n the probe count is at most 4⌊n/4⌋.
The count models scalar load positions with the
region length already available. It excludes array
creation, memory transfer granularity, bounds checks
and the supplied fold. It would be inappropriate
for callers required to verify an enclosing checksum
without equivalent prior evidence.

[ExtraIndex](../RCompress/Formats/Gzip/ExtraIndex.lean) defines the observable to include rejection
and the complete ordered descriptor sequence. A
certificate consists of byte positions whose values
force that observation for every competing byte
string of the same length. Changing an unobserved
descriptor position can change the answer. Conversely,
equal descriptor bytes fix the payload jumps and
therefore every later boundary. `certificate_iff`
proves necessity and sufficiency on each legal
input. All positions are distinct. Thus a future
implementation in this model cannot read fewer than
the indexed fold. A Boolean validator has a different
observation and can omit some identifier reads.

## Evidence

[GIndexStudy](../GIndexStudy.lean) checks 113,176 combinations of offset,
region size and contents. Of these, 12,127 succeed.
A single record occupying the full region needs
just four descriptor bytes and skips 65,531.
With 16,383 records only three bytes are skipped.

[GMarksStudy](../GMarksStudy.lean) generates 69 small layouts through length
15. Across 5,130 byte substitutions and 979,185
position masks, 6,000 masks cover the required
positions. There are 576 descriptor positions but
only 432 with an observed rejection witness. The
latter count alone does not prove the minimum for
validation.

```bash
set -eo pipefail
lake exe GIndexStudy | cmp - Research/Data/GIndex.csv
lake exe GIndexStudy --oracle | cmp - Research/Data/GIndex.txt
lake exe GMarksStudy | cmp - Research/Data/GMarks.csv
```
