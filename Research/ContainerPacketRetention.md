# Logical storage at every live packet boundary

[PacketRetention](../RCompress/Formats/Container/PacketRetention.lean)
combines the [directory bound](ContainerDirectoryBuffers.md),
[current word](ContainerActiveChunk.md) and
[resource credit](ContainerBacklogCredit.md) at one specific
checkpoint. An input can terminate with failure or be pending.
The theorem concerns successful suspensions only and does not
require a successful future. Before the frame is initialized,
at most four bytes have arrived.

## Simultaneous estimates

After initialization let N be the bytes offered, P the prefix
ending at the most recent delivery, H the pending directory
header byte count, r its row count and B the encoded bytes
retained for the incomplete word. Let K be the decoded
allowance, J the remaining allowance and D the decoded bank
byte count. Then

    P ≤ N,  B ≤ N−P < 9 + min(body cap, 2^63−1)
    H + 5 ≤ P,  2r + 5 ≤ P
    H + B + 5 ≤ N,  2r + B + 5 ≤ N
    D + J = K,  collected volume ≤ D
    H + B + D + 5 + J ≤ N + K.

In compact files the pending directory is always empty. The
two inequalities involving H and r are alternatives for
accounting. A row's bytes and overhead should not be added
twice. The model omits the length register, dictionary and
channel data structures, stored keys, counters, list cells,
temporary allocations and aliasing in a physical runtime.
Neither these bounds nor the output limit caps the number of
empty resources independently of N.

## Tests and interpretation

[LResidentStudy](../LResidentStudy.lean) inspects 4,972
prefix and cap combinations, obtaining 1,926 post-header
ledger observations. Of those, 1,187 saturate H+B+5 ≤ N.
The input set includes malformed directory copies, large
padding, dictionary references, checksums and empty resources.

For sixteen empty resources at full cap, placing the
directory last gives a queue peak of 64 header bytes and
a combined peak of 162. The middle cut has 32 and 138.
Putting it first gives 64 and 111. A low maximum between
chunks therefore need not imply the lowest simultaneous
storage. The two quantities must not be conflated.
Replay [the table](Data/LResident.csv) with
`lake exe LResidentStudy | cmp - Research/Data/LResident.csv`.

Use a distinct accounting category for temporary intake of
an entire directory, or design a verified streaming comparator.
The diagnostic ledger traverses private data to measure it.
An efficient implementation can maintain counters on update
and remove records from the pending list as matches succeed.
