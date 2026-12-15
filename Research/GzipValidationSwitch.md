# Changing an adaptive path inside a valid region

The [interior lower bound](GzipValidationPrefix.md)
gives an invalid alternative. To charge a cost on
valid workloads, the invalid alternative must be
changed without undoing the work already performed.
[ValidationSwitch](../RCompress/Formats/Gzip/ValidationSwitch.lean) carries out this construction for an arbitrary
deterministic validation tree correct at the chosen
region length.

## Rearranging the suffix

At an omitted high byte, the observation predicate
forces validity at every high-byte choice. In
particular, 255 gives a legal jump of at least
65,280 payload bytes and a valid suffix there.
Cut the original trace just before its 765th
interior request. Obtain a rejection that agrees
on all earlier reads and the exterior except the
high byte. The first identifier, second identifier,
low length and suffix beyond the long jump are
therefore fixed.

Replace the high byte of this rejection with 255.
The resulting long record can contain any payload,
so the new input is legal. It retains the original
length and records before the jump. The unchanged
answers commit the reader to the same request at
the cut, paying at least 765 internal reads. On
the other hand, the new input must now query the
high byte. Without it the reader would follow the
same trace on the rejection witness.

The conclusion `flip` needs no assumption of a
specific template, favorable probe order or absence
of repeated requests. It assumes the reader must
also reject malformed strings of the given size.
The bound here counts only the interior requests.
Combining them with required exterior reads needs
a separate disjointness argument.

## Replay

[GSwitchStudy](../GSwitchStudy.lean) embeds the record chain among independently
generated preceding and following fields. For 56
valid combinations the full region occupies 65,535
bytes. A modified interior answer first produces a
rejection. Switching the high byte then gives a
single large record between the old boundaries.
The trace agrees up to the changed request and the
reader now probes the previously skipped high byte.
The test policy scans extra exterior positions for
clarity. Its total cost is not an optimality claim.

Replay [GSwitch](Data/GSwitch.csv) with `lake exe GSwitchStudy | cmp - Research/Data/GSwitch.csv`.
