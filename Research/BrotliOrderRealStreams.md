# Decoding from the globally ordered standard rows

[PrefixDeployment](../RCompress/Formats/Brotli/Snapshots/Order/PrefixDeployment.lean) uses the verified row builder in the ordinary and pooled shared resolvers. The row length for the minimum theorem is exactly the standard population for the requested base length. The semantics and space guard do not need this extra premise. All testing uses the original payload bytes, including for custom transforms.

The 1,324-byte result is an executable observation about one dictionary. The universal statements concern optimality within the representation and equality of the decoder functions. A smaller model footprint does not establish higher native throughput. For infrequently used tables the setup required for only six bytes of further saving merits particular scrutiny.

[MNTestsStudy](../Experiments/MNTestsStudy.lean) verifies complete serialized references, varied Shift ranks, multiple occurrences of the same source and output budgets reduced by one in [MNTests](Data/MNTests.csv). The fields encode internal metadata only. Reproduce with `lake exe OrderPhysicalStudy MNTests | cmp - Research/Data/MNTests.csv`.
