# A hard byte boundary for a streaming consumer

A [directory consumer](ContainerDirectoryFeed.md)
must never read past its enclosing chunk while
trying to complete a row. [ActionScan](../RCompress/Formats/Container/ActionScan.lean) turns an arbitrary
byte consumer into a scanner for exactly n bytes.
A successful outer read requires a prefix of
that length, a successful close of the consumer
on that prefix and an unchanged suffix.

## State and boundaries

For a positive remainder, store the consumer
state and the number of bytes beyond the next
required byte. After each successful step either
wait for the remaining bytes or finalize. A zero
length finalizes the initial state immediately.
A refused step rejects before issuing another
read. An unfinished field at the exact boundary
is offered no bytes from its neighbor.

The general `waiting` equivalence characterizes
pending output in both directions. There are no
leftover bytes when waiting. The pending counter
plus one equals the originally declared length
minus consumed bytes. The stored inner state
equals ordinary consumption of that prefix.
`calls` bounds scanner transitions by the smaller
of available bytes and n. On success exactly n
are charged.

The count adds no byte list of its own. The
consumer can retain data and can perform nontrivial
work on each transition or at finalization.
Physical storage and allocation therefore depend
on the chosen inner stage. Validate a length
before converting it to a bounded counter.

## Evidence

[QLimitStudy](../QLimitStudy.lean) surrounds directory data with fixed
following bytes, varies the declared lengths,
adds the 63-bit maximum and tests different earlier
row queues. A separate implementation slices the
available data only when the declared size fits.
All 798 cases and 60,150 packet cuts agree.
The run visits 20,915 pending states and checks
the exact length identity on each.

Replay [QLimit](Data/QLimit.csv) with `lake exe QLimitStudy | cmp - Research/Data/QLimit.csv`.
