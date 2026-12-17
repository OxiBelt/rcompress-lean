# Exact recovery of a selected policy

[RetrievePolicy](../RCompress/Algorithms/Reservation/RetrievePolicy.lean) makes reconstruction conditional on a valid [descriptor](ReservationDescriptor.md) at the same target and shape. The zero target returns the empty list. A positive target v recovers v followed by the inverse chain from the stored parent. If another efficient policy shared this price, the smaller-loss alternative would dominate it unless both losses tied. Uniqueness of a cheapest constrained policy then identifies the history.

[NUReadStudy](../Experiments/NUReadStudy.lean) checks every recovered list and distinct terminal prices in [NURead](Data/NURead.csv). Decoding a single middle choice requires only the corresponding path. A consumer accepting externally supplied descriptors should check their membership before relying on this theorem. Reproduce with `lake exe GrowthFrontierStudy NURead | cmp - Research/Data/NURead.csv`.
