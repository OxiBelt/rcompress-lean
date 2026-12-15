# Joint pressure at byte boundaries

## Observation

After a packet has been processed, what octets must survive until
input resumes? Maxima for separate buffers cannot simply be added.
The directory can be accumulating or releasing header copies while
another body is arriving. These processes interact with the choice
of directory position.

[ArchiveProfile](../RCompress/Formats/Container/ArchiveProfile.lean) defines `Within` by quantification over **all** prefix and suffix
splits. On a failed transition no further state is available. Live
prefixes before the failure still count. `Occupancy.exact` proves the
equivalence with a single walk. The open-right variant `before`
includes the state just before the last byte. `endpoint`, `append`
and `split` let a planner summarize consecutive spans and count
the state at their join exactly.

## Accounting choices

* In the buffered path charge pending header bytes and any retained
  length field and body bytes. `ledger` shows exact agreement with the
  [checkpoint report](ContainerPacketRetention.md).
* In the [packed reader](ContainerPackedArchive.md), count the pending
  and actively copied headers and ordinary payload bytes. Hold the
  length in a single fixed register, count padding numerically, and
  match old rows in place. A compared suffix is a borrowed view, so
  charge its backing header only once. The reference lists do not
  model allocator size.
* Both paths exclude the fixed control and field registers, length
  counters, pointer arrays, decoded bank, caller buffers and temporary
  storage during a step. Charge these separately before a practical
  memory decision. A native packed representation may increase fixed
  overhead. Neither measurement bounds total working memory.

## Executable comparisons

[KCutStudy](../KCutStudy.lean) independently restarts each driver for every prefix and
compares the resulting maxima with the walk. This oracle is deliberately
quadratic in offers. The walk uses one transition per attempted byte.
An implementation that repeatedly sums header lengths can still do
superlinear work. Maintain charged volume incrementally or precompute
the envelope from the source.

[KCut](Data/KCut.csv) records first peak indices and live prefix counts for 14 inputs
and four caps. With cap 512 the same ten small resources cost 62, 82
and 102 variable bytes with an early, middle and late index. The packed
costs are 42, 22 and 42. With padding and the late index the figures
become 170 and 42. A flipped padding byte is rejected sooner by the
streaming reader. Measure accepted and rejected paths separately.
These are observations on fixtures. A general placement theorem needs
to account for order, size changes and the timing of the final byte.

Reproduce with `lake exe KCutStudy | cmp - Research/Data/KCut.csv`.
