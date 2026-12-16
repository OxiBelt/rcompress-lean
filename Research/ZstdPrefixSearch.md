# Run the feasible order throughout the ring

## Optimize the intermediate rows

[PrefixSearch](../RCompress/Formats/Zstd/Joint/PrefixSearch.lean) runs [the feasible relation](ZstdPrefixRelaxation.md)
inside the circular solver rather than filtering completed
rows afterward. Its [answer transport](ZstdPrefixSelector.md)
returns the original tariff contract. Consequently every
selected witness replays and gives its stated byte count.
Restricted price sets agree with the box solver. Full-depth
sets agree with the independent product oracle.

The four implementations have pointwise equal comparison
results. Extensionality and proof irrelevance lift that to
identity of the solution lists. No assumption about an
identical tie strategy between this order and the coarser
box relation is needed.

## End-to-end prices

[ZSolvedStudy](../ZSolvedStudy.lean) checks every binary source through seven bytes for
three widths and three history limits. Each of 2,295 requests
runs all four correlated policies. The oracle enumerates
315,771 combinations. All 2,319 final labels replay. The
box implementation returns the same witnesses on this short
grid as well. Reproduce [ZSolved](Data/ZSolved.csv) with `lake exe ZSolvedStudy | cmp - Research/Data/ZSolved.csv`.

A different implementation of the feasible comparison can
be substituted by proving the boolean condition, without
redoing the graph or packing proof. The exhaustive test
remains suitable only for small controls.
