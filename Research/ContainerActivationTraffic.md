# Sharp work bounds for the release calendar

The [calendar](ContainerActivationCalendar.md)
does not by itself show that carrying events saves
work. [ActivationWork](../RCompress/Formats/Container/ActivationWork.lean) instruments the same branch decisions
with counts of threshold tests and deferral
attempts. Treat a failed comparison as work even
when no event is retired.

## Amortized charge

Every successful comparison removes one event.
There can be at most one failed comparison in a
query. If all m events are removed and there is
a final successful removal, that query cannot
also fail on a following event. Otherwise the
unconsumed event itself accounts for the missing
success. The induction establishes at most m+n−1
tests using natural subtraction, including empty
inputs and zero queries. A deferred charge also
requires removal, so at most m attempts occur.

The test bound is tight with a series of immediate
events followed by one threshold that remains
out of reach. The deferral bound is tight when
every threshold can be retired before its release.
These are separate witnesses. The bounds exclude
initial ordering, calendar clearing, the running
sum updates, the price function itself and result
storage. An attempted update can have no effect
if the date is outside the array.

## Negative and positive workloads

[DStepsStudy](../DStepsStudy.lean) runs four patterns per event and query
setting. With 1,024 events and 1,024 queries the
test-saturating case charges 2,047 comparisons
versus 1,048,576 for independent sweeps. The
deferral example charges 1,024 updates. In the
never-activated case both strategies make 1,024
tests. A calendar could then add overhead without
reducing comparisons. Across the generated cases
the totals are 56,470 shared tests and 4,832,782
independent tests.

Replay [DSteps](Data/DSteps.csv) with `lake exe DStepsStudy | cmp - Research/Data/DSteps.csv`.
