# Maintain the candidates with two FIFO lists

The [ordered queue proof](ContainerRestartQueues.md)
reduces minimum selection to comparing two heads.
Its list filter still tests all active start positions.
[TileLinear](../RCompress/Formats/Container/TileLinear.lean) uses a forward list of available heads and
a reversed rear list of later insertions for each
of the two fee classes.

## Why checking the head is enough

Before processing position i every stored position
j satisfies i ≤ j+D. After adding a block the
comparison becomes strict. Only a candidate at
j = i−D could expire. Within each class positions
increase strictly. If any candidate expires it must
be the oldest, and every other member remains
eligible. This proves equality to filtering after
testing just the head.

When removal empties the forward list, reverse
the rear list once. Insertion at the back can
prepend to that list except when an empty queue
needs a first visible element. `Stable` rules
out invisible live entries behind an empty front.
The implementation reads the two visible heads
without constructing their combined view.
`refine_step` proves the state correspondence
and `wire_minimum` transfers the exact size result.

A queue update can occasionally move many entries.
For a hard latency target consider bounded ring
storage or scheduled copying and recheck the
refinement. The two-list result does not establish
a constant worst time per update. The saved
predecessor chain is another resource.

## Checks

[TFifoStudy](../TFifoStudy.lean) compares each transition with both
the abstract queues and the full scan across
144 streams of 257 blocks. It varies four caps,
nine depth limits and four leading-tile patterns.
All 37,008 steps match the abstract representation
and the reference price. There are 5,524 observed
nonempty rear-list reversals. Different tie choices
leave only 20 streams with the exact same final
cut list as the full scan.

Replay [TFifo](Data/TFifo.csv) with `lake exe TFifoStudy | cmp - Research/Data/TFifo.csv`.
