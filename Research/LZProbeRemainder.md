# Recover pending samples from the remaining keys

A failed prefix is evidence that each tested coordinate is zero.
To reconstruct the pending sample list, retain exactly the samples
whose positive coordinates are contained in the remaining set.
The header bit does not participate in this test.

[ProbeRemainder](../RCompress/Algorithms/Waves/ProbeRemainder.lean) starts from the unrestricted list and proves the erase
identity under duplicate-free keys, excluding the shared header
from the erased coordinates. Removing a positive coordinate
removes the sample. Removing a negative coordinate keeps it.
Hence any ordering of the already inspected set has the same
effect, including the multiplicity of repeated observations.

[JFilterStudy](../JFilterStudy.lean) compares reconstruction after every prefix with explicit
stepwise filtering. Reproduce [JFilter](Data/JFilter.csv) with `lake exe JFilterStudy | cmp - Research/Data/JFilter.csv`. A future port
can prepack the positive-key sets and test subset membership with
bitwise operations. This stage proves the logical filtering rule.
