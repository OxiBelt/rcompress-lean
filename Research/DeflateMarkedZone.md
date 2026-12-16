# Reserve the distance suffix before placing a literal

[MarkedZone](../RCompress/Formats/Deflate/Coupled/MarkedZone.lean) accounts for the suffix in each
[capacity case](DeflateCapacityCases.md). There is always one
distance slot. If K = 8 and Z = 0 the suffix must contain
at least eight active distance entries. If K = 8 and J = Z,
a one-slot suffix would be an empty distance tree represented
by a single zero. That contradicts the direct-zero requirement.

With two marks, at most 14 other positions are available outside
long runs through the end marker. The split can put no long run
before the literal, one on each side, or none between the marks.
This gives i ≤ 14, 103 ≤ i ≤ 152, or i ≥ 241.

[KCZoneStudy](../KCZoneStudy.lean) minimizes the required non-long capacity over all three
allocations and records sensitivity to one extra slot in [KCZone](Data/KCZone.csv).
A relaxation dropping just one reserved suffix slot yields four
false candidates. Reproduce with `lake exe KCZoneStudy | cmp - Research/Data/KCZone.csv`.
