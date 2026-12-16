# Exact threshold-query budgets

## Matching construction and impossibility

[AddressOptimum](../RCompress/Formats/Zstd/Joint/AddressOptimum.lean) translates each [lane schedule](ZstdParallelAddress.md)
to a tree sending exactly the prescribed probes and branching
on the count of returned true flags. Its path budget and
simulation proof supply the converse to the [adaptive upper
bound](ZstdAdaptiveLower.md). Hence a budget triple is feasible
for N distinct ordered targets exactly when the
[capacity optimizer](ZstdProbeSynthesis.md) covers N.

At two rounds a 36-target table admits five probes then
five more. For 37, five then six suffice. The theorem
`necessary` excludes every smaller comparison budget
irrespective of lane cap. This counts comparison resources
in the stated query model. Extra arithmetic on the address,
reduction and communication time are outside that model.

## Does one less region matter?

[ZAddressStudy](../ZAddressStudy.lean) evaluates two layout sizes, ten lane caps and six
round limits. At each feasible setting it runs all targets
through both the synthesized tree and mixed-radix probes.
There are 85 feasible settings. Under a lane cap of 36,
the five-round budget is six comparisons for both layouts.
At four rounds, 36 regions need six and 37 need seven.
At three rounds, the costs are seven and eight.

Reproduce [ZAddress](Data/ZAddress.csv) with `lake exe ZAddressStudy | cmp - Research/Data/ZAddress.csv`. Width 133 reduces comparison
demand at some depths compared with [width 128](ZstdLayoutCatalog.md).
The divisor and code-table effects still need separate
evaluation. Each bound assumes the ability to query
thresholds independently.
