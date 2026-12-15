# Linear queue work and reconstruction

A [two-list implementation](ContainerRestartFIFO.md)
can have a costly individual operation. [TileQueueCost](../RCompress/Formats/Container/TileQueueCost.lean)
bounds the total update work and revises the way
the final cuts are reconstructed.

## What is counted

Every inserted entry initially contributes one
unit of credit. Count it as moved if a reversal
makes it available on the forward list, including
the singleton case. At each step the moved count
plus the new reverse-list lengths equals one plus
the previous reverse-list lengths. Thus total
movement is at most the number of inputs when
starting empty. No assumption of uniformly
distributed fees or expirations is needed.

Charge one position test for each nonempty head
before expiry and one price comparison if both
heads are present after insertion. This gives
at most three charged tests per input. It excludes
testing list emptiness, evaluating the fees,
addressing entries and handling allocation.
The active population bound excludes predecessor
indices. Returning an entire plan can require
a linear history.

## Reconstruction

The reference recurrence repeatedly takes long
prefixes to recover earlier groups. Instead begin
with reversed input. The cut positions already
arrive in descending order. Split off the next
run, reverse it once and prepend to the answer.
The proof equates this procedure with the slicing
specification. At most n block positions are split
off in total and a valid plan has at most n cuts.
The initial reversal and restoring group order
also require traversals. These are group-level
steps, excluding actual payload serialization.

## Evidence

[TMeterStudy](../TMeterStudy.lean) covers 126 combinations of block count,
maximum depth and leading-tile pattern. On 4,096
alternating blocks with depth 128, the queues
use 4,095 price comparisons and 12,284 tests in
all. The corresponding scan has 512,064 price
comparisons. At another setting one update moves
64 entries, so the aggregate bound must not be
used as a per-request latency guarantee.

Replay [TMeter](Data/TMeter.csv) with `lake exe TMeterStudy | cmp - Research/Data/TMeter.csv`.
