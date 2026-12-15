# Remove thresholds already reflected at zero shift

For the [moving address price](ContainerDirectoryPrice.md)
an address can already occupy several bytes at
shift zero. The corresponding thresholds of zero
are always reached. Charging them once per
placement is unnecessary.

[PositiveThreshold](../RCompress/Formats/Container/PositiveThreshold.lean) removes all zero thresholds, increasing
the base by their multiplicity. The active-event
count at every nonnegative guess decomposes into
that removed constant plus the active positive
events. Consequently the fixed-point equation
and its least solution are unchanged. Each moving
address contributes at most eight positive events.

## Multiple placements

Use the payload of the unshifted directory as a
common base. Give each address a release position
when moving the insertion gap backward across
the source. At a query only the addresses on the
shifted side should contribute positive events.
Increasing that side activates more rows without
decreasing the least price. The remaining thresholds
therefore fit the [release calendar](ContainerActivationCalendar.md).

The transformation trades an initial width computation
for fewer scheduled events. For addresses all below
128 nothing is saved in event count. Large physical
addresses can have several zero crossings already
accounted for. A port must avoid including those
bytes in the base and the event list simultaneously.
An unclipped address overflow also remains an
independent feasibility failure.

## Checks

[DBaseStudy](../DBaseStudy.lean) compares each released address set with the
actual moving subset and each score with the direct
fixed-gap solver. Fifty-four configurations provide
3,090 price queries. Of 24,288 potential crossings,
16,233 remain positive. In the largest-spacing
256-row case, 294 of 2,048 remain. This counts
list entries, without claiming proportional time
or memory savings.

Replay [DBase](Data/DBase.csv) with `lake exe DBaseStudy | cmp - Research/Data/DBase.csv`.
