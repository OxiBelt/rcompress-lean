# Compare copied headers while reading the row

The [row fold](ContainerDirectoryKeys.md) needs
a complete entry only when the row is a promise
for a future resource. For an earlier resource
the expected bytes are already available.
[DirectoryScanner](../RCompress/Formats/Container/DirectoryScanner.lean) builds a scanner from this distinction.

## Two paths through a row

Read an absolute pointer with the [bounded register](ContainerVarintStep.md).
If there is an expected row, compare the pointer
before reading the length. Then compare the declared
header length before inspecting its contents.
Match the received bytes one at a time against
the stored header. A disagreement rejects at the
first bad byte. No second copy of a matching header
is needed. After the last byte, release the old row.

When no earlier row remains, collect only the
advertised header using a countdown and reversed
bytes. Store the recovered pointer and header
as a new promise. A zero-length header is permitted
by the row grammar. Its inability to match any
real entry is a separate layout question.

`row_iff` relates both cases to the independent
entry parser, a specified reconciliation step
and the exact unread suffix. `rejects_pointer`
and `rejects_size` identify earlier stopping
points. Successful consumption takes exactly
the bytes of the row. In the comparison path
the caller can still hold the current full
expected entry until the row finishes. In the
other path the accumulator grows with the header.
Admission of the enclosing directory must bound
the bytes supplied to this scanner.

## Replay

[QRowStudy](../QRowStudy.lean) varies pointer size up to 2^63−1, header
length through 261, redundant varint groups,
earlier and later entries and three types of
mismatch. It compares the gate after every split
and checks the exact stopping point. Of 1,080
inputs, 456 succeed. The 86,910 split checks
preserve the same outcome and leftover bytes.

Replay [QRow](Data/QRow.csv) with `lake exe QRowStudy | cmp - Research/Data/QRow.csv`.
