# Pareto schedules for speculative length reads

The [depth optimum](ContainerVarintDepth.md) assumes
all input lanes may be inspected at once. A staged
reader can inspect a few bytes, stop on a terminal
group or continue with a larger group. The useful
tradeoff depends on field lengths and the cost of
extra reads.

[VarintSchedule](../RCompress/Formats/Container/VarintSchedule.lean) enumerates all compositions of nine into
positive group lengths. There are eight potential
boundaries and 256 schedules. A group of size g
may inspect at most g−1 bytes beyond a terminator.
The reader still clips to available input and
remaining field capacity. Packet cuts preserve the
scalar result. The tariff calculation for a complete
schedule assumes enough input is available to
execute those groups.

## Which split is better?

Sum inspected lanes, sequential groups, binary
joins and tree levels over one workload. Maintain
nondominated choices subject to a separate limit
on maximum extra bytes. Write N for the number
of fields and P(k) for the number longer than k.
The proof of `switch` shows that (4,4,1) strictly
dominates (1,8) exactly when

    0 < P(1)
    P(4) + P(8) ≤ P(1)
    2 (N + P(4)) ≤ 3 P(1).

These conditions use the four stated charges
without scalar weights. They do not guarantee
dominance over every other schedule. Where
overread matters the schedules also need to
satisfy the requested cap.

## Checks and use

[VCutStudy](../VCutStudy.lean) checks the composition set against a
boundary enumeration and runs all schedules on
all 512 continuation masks. It computes direct
execution charges and pairwise domination for
six histograms and five overread limits. The
recorded 1,580 survivors include ties. Short
fields give 180 rows across limits while the
all-nine workload gives 392. Some groups can
be unvisited in a workload, so different complete
schedules can legitimately have identical scores.

A port should retain a scalar short-input path
and select a plan only under its stated packet
and inspection limits. Replay [VCut](Data/VCut.csv) with `lake exe VCutStudy | cmp - Research/Data/VCut.csv`.
