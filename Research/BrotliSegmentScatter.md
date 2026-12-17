# Assemble by ordered concatenation

[OrderedFragments](../RCompress/Formats/Brotli/Segmentation/OrderedFragments.lean) composes the unit partition recursively, omitting only empty follower slots in the flattened result. This supplies a reference output rule for a scatter to destination slices beginning at the original leaders.

The executable list flatten is a sequential assembly model. The theorem justifies the identity of the assembled bytes while the separate address proof establishes disjointness of positions. Neither establishes a particular machine's scatter cost.

[MEFlattenStudy](../Experiments/MEFlattenStudy.lean) records the checks in [MEFlatten](Data/MEFlatten.csv). Reproduce with `lake exe BrotliFragmentsStudy MEFlatten | cmp - Research/Data/MEFlatten.csv`.
