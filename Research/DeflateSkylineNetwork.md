# Verify a five-level parallel selector

Split at half the leaf capacity. Pad a missing position by an
empty leaf. The two subtrees have the required capacities even
if the actual list ends inside the first half. [SkylineNetwork](../RCompress/Formats/Deflate/Learned/SkylineNetwork.lean) proves
the full modeling relation by induction on depth and uses the
[parallel composition law](DeflateSkylineSplit.md).

Five levels provide 32 leaves for at most 27 optional slots.
The resulting equivalence is stronger than coordinate membership.
It retains the exact scalar list after the same initial bank
writes. A lane implementation can therefore produce flags and
use an order-preserving gather.

[JVectorScanStudy](../JVectorScanStudy.lean) varies which input band endpoints are offered and checks
the summary and output against scalar execution. Reproduce
[JVectorScan](Data/JVectorScan.csv) with `lake exe JVectorScanStudy | cmp - Research/Data/JVectorScan.csv`. A tree with insufficient capacity could drop
high lanes. The theorem requires the stated length test. No
hardware vector width, latency or speedup is inferred.
