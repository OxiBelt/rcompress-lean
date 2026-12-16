# Reuse the reverse table across entering histories

## Pay for the interior once

The [record theorem](ZstdDeferredState.md) exposed the
absence of an entering-history dependency before closure.
[DeferredPlanner](../RCompress/Formats/Zstd/Reverse/DeferredPlanner.lean) proves equality of every circular store after any
number of recurrence steps. Projecting the root and
closing at any requested starting triple therefore yields
the exact ordered result of a separate search.

This design supports several possible repeat histories
with the same source, graph and decoder resources. It
does not add dictionary bytes. Changing the byte
history, active history limit, width or candidate visits
can invalidate reuse. Transmitting the survivors still
requires the planner's emission conditions.

## Build count versus closure cost

[UBankStudy](../UBankStudy.lean) compares ten workloads with six starts each.
At width eight on the 15-byte witness, 56 root rows
give five distinct fine price lists across the six
starts. The ten shared preparations replace sixty
independent builds. All 90 selected results match.
Reproduce [UBank](Data/UBank.csv) with `lake exe UBankStudy | cmp - Research/Data/UBank.csv`. Closure is still repeated
per start, including the final Pareto selection. The
build-count comparison excludes any effects of compiler
sharing or live-memory pressure.
