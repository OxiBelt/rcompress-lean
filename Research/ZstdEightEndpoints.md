# Ten lower tests suffice for all 241 price equalities

[EndpointOracle](../RCompress/Formats/Zstd/Huffman/Reduction/EndpointOracle.lean) chooses the first position in each of the ten groups. The global minimum cannot decrease to the right. The compact method is already bounded by the target at the right. That sandwiches both prices once a lower bound is available at the left.

The file defines the precise finite predicate and proves what follows from it. [KOScoreProofStudy](../KOScoreProofStudy.lean) records the endpoint values and independent agreement within each group in [KOScoreProof](Data/KOScoreProof.csv). The executable agreement is evidence for the premise. No unrestricted-optimality theorem for this compact dispatch is asserted without that premise. Reproduce with `lake exe KOScoreProofStudy | cmp - Research/Data/KOScoreProof.csv`.
