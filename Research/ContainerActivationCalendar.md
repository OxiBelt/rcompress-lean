# A finite release calendar for directory prices

The [functional sweep](ContainerActivationClock.md)
adds one to all future prices after a release date.
That operation is a suffix increment. For a known
number n of sequential queries, represent it by
a difference array and one current amount.

[ActivationArray](../RCompress/Formats/Container/ActivationArray.lean) initializes n zero cells. Once an event
threshold is reached, consume the event. Increment
the current amount if the event has already been
released. Otherwise increment the cell at its
future date. After finishing a query, carry the
running amount and apply the next due increment.
A release beyond the horizon can be ignored.
Guard array accesses before converting a potentially
large date to a machine index.

## Refinement and storage

The proof relates current and future totals to the
functional payment model. It checks the effect of
each array update on earlier, same and later
indices and carries the invariant across settlement.
For an ordered event list and monotone pricing
function the result vector equals a fresh solve
at every query. The `entry` theorem exposes the
least-price property for any successful lookup.

The calendar uses n natural-number cells in addition
to the remaining events, result and running amount.
Initialization and visiting all due cells take work
proportional to n. Counts may exceed a byte. The
model does not assume in-place array modification
or assign a cache cost. A sparse event queue could
be preferable when the horizon is much larger
than the number of releases.

## Evidence

[DBumpStudy](../DBumpStudy.lean) varies event count, horizon, base and
release patterns. It compares 36,144 returned
entries with the functional implementation,
including zero horizons and dates beyond the
last query. A further 65,536-query sequence
with delayed events must yield the exact price
of each increasing count.

Replay [DBump](Data/DBump.csv) with `lake exe DBumpStudy | cmp - Research/Data/DBump.csv`.
