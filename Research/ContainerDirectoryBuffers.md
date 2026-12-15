# Bound unmatched rows and bytes during validation

At a completed prefix, the queue may consist of earlier
observations or outstanding advertisements. The two cases
admit different estimates. The proof cannot assume an
eventual successful match. A possible promise that has
not yet been checked need not be a valid content header.

[DirectoryBuffers](../RCompress/Formats/Container/DirectoryBuffers.lean)
uses P for delivered byte count, B for encoded body cap,
H for the sum of stored header lengths and r for the number
of stored directory entries. The following inequalities
hold on a prefix with a complete frame grammar witness.

| Queue state | Bound |
| --- | --- |
| Before the first directory | 3r ≤ H and H + 5 ≤ P |
| After the directory | H + 2r + 2 ≤ B and H + 2r + 8 ≤ P |
| Permanent mismatch | H = r = 0 |

An actual content header needs a nonempty length field
and at least two more header bytes. These bytes are
disjoint in a sequence of chunks. For an advertised
entry each pointer and header length needs at least one
byte, even if the header is empty. Add a directory tag
and the repeat pointer. Add the directory's own length
and the initial five bytes for the global input bound.
The unmatched rows are a suffix of the encoded directory.

## A boundary that matters

A ten-byte syntactically parsed frame contains a directory
listing one row at address five with no header bytes.
The four-byte payload accounts for tag, repeat pointer,
entry offset and zero length. The reduced comparator keeps
this entry when no content is present. Both inequalities
for advertisements are tight at body cap four. The
theorem `zero_copy` checks the actual parser result and
pending state. This deliberately cannot be a complete
valid archive.

[LBufferStudy](../LBufferStudy.lean) examines all completed
frame prefixes from fixtures and generated placements,
including 150 before and 140 after the first directory.
Five post-directory states reached the local cap bound.
Replay [the results](Data/LBuffer.csv) with
`lake exe LBufferStudy | cmp - Research/Data/LBuffer.csv`.

A port must provision row metadata as well as copied
bytes. Two zero-length objects still require two records.
The equations omit transient matching space, sharing of
buffers, machine word sizes and the consumer's resource
retention. The enforced encoded cap alone does not bound
the pre-directory queue across arbitrarily many chunks.
