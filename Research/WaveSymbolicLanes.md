# When one snapshot gather suffices

## Equations

Use zero-based lane indices i. A literal carries its value. A
distance d greater than i reads history at distance d−i from the
unchanging snapshot. If d ≤ i the source is earlier lane i−d.
At equality the source is lane zero, so an inclusive comparison
in the other direction would be incorrect.

[SymbolicLanes](../RCompress/Algorithms/Waves/SymbolicLanes.lean) defines `Describes` using a completed independent output.
It requires each local address to be strictly earlier, each
external address to be valid, and every value equation to hold.
`describes_iff` proves both directions with the
[byte program](WaveByteProgram.md). An implementation cannot
arbitrarily assign zero to an out-of-bounds lane or treat a
cycle as a valid byte.

`issue` materializes literal lanes and gathers snapshot bytes. It
refuses unresolved lanes. `issued` gives the complete success
and refusal equation under the description invariant.
`direct` characterizes the successful schedules in terms of
distances alone. Lane resolution can load a literal from the
descriptor of a different lane only if the schedule charges a
separate forwarding operation.

## Checks and costs

[WLaneStudy](../WLaneStudy.lean) exhausts length zero through seven over one literal and
four backward distances, under four initial histories. The
178,176 admitted readings classify 258,782 literal, 361,866
history and 581,957 internal positions. The 1,562 direct cases
reflect a synthetic alphabet biased toward short distances. They
give no estimate of typical real-world behavior. Reproduce [WLane](Data/WLane.csv)
with `lake exe WLaneStudy | cmp - Research/Data/WLane.csv`.

One classification, one descriptor and at most one external byte
read per lane suffice in this model. Masked inactive lanes must
never issue an access. A future implementation may encode the
three kinds with tags or disjoint numeric ranges and must charge
construction of any lane permutation separately.
