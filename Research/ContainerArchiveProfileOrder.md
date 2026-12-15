# Why the header-only frontier loses placements

## Restoring the order

In the [general formula](ContainerPeakComposition.md) the
packed directory contributes zero extra body charge and the
footer contributes 1 + width(position). Consequently the left
term becomes the greater of the accumulating peak and this
footer charge. The right term is the discharging peak.
The first term is nondecreasing with physical position and the
second nonincreasing. This remains true when some positions
are excluded by ordering or by the placement arithmetic.

[PeakPlacement](../RCompress/Formats/Container/PeakPlacement.lean) reuses the existing site type. For a **repriced** site its
left and right fields now mean these two directional bounds and
the field named `cost.queue` holds their maximum. The query,
position, span, file size and directory completion point retain
their meanings. Avoid mixing original and repriced sites in a
single comparison. The proof preserves the comparison geometry
and the two-sided scan therefore equals the full pairwise Pareto
filter on this new list. No monotonicity of file size or directory
availability is required.

## A failed shortcut

Run the original header-only Pareto filter. Replace the queue cost
of each survivor by the new peak and filter once more. This can
permanently lose a useful candidate. For three resources with a
125-byte raw middle payload and empty outer payloads, the restricted
minimum is **136**, while the full minimum is **131**. The current
resource's full raw header is already owed on one side but has yet
to arrive on the other. A queue comparison at directory completion
ignores that asymmetry.

[MRoleStudy](../MRoleStudy.lean) tests the old and new filters over six source counts, every
location for a special payload and five sizes. For each gap the
new price is checked against the actual file, extracted content
acceptance and the byte-level peak. Repricing the restricted set
loses a member in 54 of 175 settings, increasing the minimum in
53 of them. Ties in size, mass and payload pattern are deliberately
retained. Reproduce [MRole](Data/MRole.csv) with `lake exe MRoleStudy | cmp - Research/Data/MRole.csv`.

The definition `oracle` recomputes summaries independently by gap
and can require quadratic row visits. It is a reference. A future
planner should keep all eligible sites until charging them and use
shared directional scans before selecting survivors.
