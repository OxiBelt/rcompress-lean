# Exact work for the subset grid

[SubsetBounds](../RCompress/Formats/Brotli/Snapshots/Order/SubsetBounds.lean) maps the present-label lists to the independently proved subset count for the earlier probe-order problem. Each label occurs in half the masks. The array dimension and the permutation invariant also give the expanded witness volume directly. The current member extraction performs n·2ⁿ bit tests. Computing the rewards and handling ties add work.

Expanded volume counts positions in the logical sequences. A persistent list can share suffixes, so it would be incorrect to infer that all those positions necessarily occupy different heap nodes. A compact alternative will instead give an explicit cell format and byte bound.

[MMLimitStudy](../Experiments/MMLimitStudy.lean) counts positions from every array entry, the number of bit tests implied by construction and the logical witness lengths in [MMLimit](Data/MMLimit.csv). No comparisons with hardware timing are implied. Reproduce with `lake exe OrderGridStudy MMLimit | cmp - Research/Data/MMLimit.csv`.
