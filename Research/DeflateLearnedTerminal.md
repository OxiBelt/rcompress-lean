# Relate a shortened ring to the complete suffix trace

Define the reference trace by the full occupancy solver. A reduced
ring need only agree on the newest min(radius,N) positions, indexed
by their insertion times. [LearnedTerminal](../RCompress/Formats/Deflate/Learned/LearnedTerminal.lean) proves step equality by splitting
on the new edge. A disabled token has no output regardless of
its suffix. Otherwise the age bound supplies the same row and the
same live flag in both rings. Equal proposals retain their original
order through pruning.

[JBriefStudy](../JBriefStudy.lean) compares the arrays at every still-readable age, the
currently produced rows and the occupancy integers. Reproduce
[JBrief](Data/JBrief.csv) with `lake exe JBriefStudy | cmp - Research/Data/JBrief.csv`. The wrap count uses integer division of the
number of updates by slot count, reported as zero at capacity
zero. The terminal row is included among updates.

The slot totals aggregate separate workloads. They are neither a
peak allocation nor a bound on the number of labels. A future
implementation can discard inactive positions immediately, but
it must check eligibility before interpreting a stale value beyond
the shorter horizon.
