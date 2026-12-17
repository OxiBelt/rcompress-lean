# Compose independently scheduled frame series

[CompressedSeries](../RCompress/Algorithms/Reservation/CompressedSeries.lean) allows the two component proofs and the joined run to choose their own strategies. Frame semantics and dictionary policy remain fixed. The proof combines strategy independence, stream composition, the packet theorem and determinism at insufficient credit. A switch is justified at a complete frame boundary. Mid-frame controller replacement needs a separate invariant.

[NZStreamStudy](../Experiments/NZStreamStudy.lean) checks the external vectors in selected pairs, including both repeated long cases in [NZStream](Data/NZStream.csv). For outputs through 4,096 bytes it also inserts empty packets and cuts around the frame join. Long cases exercise whole-series decoding. Arbitrary cuts for them follow from the theorem. Reproduce with `lake exe ScheduledZstdStudy NZStream | cmp - Research/Data/NZStream.csv`.
