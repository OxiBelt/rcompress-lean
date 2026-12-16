# Reduce adaptive probing to the all-false path

The pivot input has all independent bits false. If its execution
queries occupancy, the same key must be queried on every all-false
fee assignment. Otherwise transcript agreement would contradict
the pivot. A positive fee also forces the header. With a live
header every fee must be read. This proves the first case.

In the other case use the pivot's edge order. Until the first
positive answer, [causality](LZProbeTranscript.md) forces every
one of these keys in the old tree. At a positive answer the old
tree must inspect occupancy. If live, it must inspect all other
edges too. [ProbeInclusion](../RCompress/Algorithms/Waves/ProbeInclusion.lean) proves these inclusions by induction over the
remaining pivot trace. The tree can branch arbitrarily after
departing from that trace.

[JFamilyStudy](../JFamilyStudy.lean) compares inputs and query sets for every small tree,
including the two possible header states at zero edges. Reproduce
[JFamily](Data/JFamily.csv) with `lake exe JFamilyStudy | cmp - Research/Data/JFamily.csv`. Inclusion concerns the distinct observed keys.
An arbitrary starting tree may repeat questions.
