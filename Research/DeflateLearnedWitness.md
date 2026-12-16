# Verify a Cartesian oracle for learned prices

[LearnedWitness](../RCompress/Formats/Deflate/Learned/LearnedWitness.lean) constructs every parse, filters by occupied symbol indices
and crosses each remaining path with every rebasing and direct
issue schedule. It uses the actual writer-side bit list length.
Neither graph pruning nor the optimized period recurrence is used
to enumerate this product. A generic quadratic comparison then
deletes duplicate and dominated pairs.

The [physical theorem](DeflateLearnedProduct.md) implies that
every feasible price survives this enumeration before pruning.
For positive width with the full depth condition, the resulting
price set equals the optimized returned set. Their representatives
and order of enumeration can differ.

[JPhysicalStudy](../JPhysicalStudy.lean) exercises two codebooks and all-zero sources through six
bytes. At four bytes a copy permits fewer bits while four independent
literals permit fewer issues. Reproduce [JPhysical](Data/JPhysical.csv) with `lake exe JPhysicalStudy | cmp - Research/Data/JPhysical.csv`. The
number of partitions and rebasing programs grows rapidly. Use this
oracle for small cases and the proof when complete products no
longer fit in memory.
