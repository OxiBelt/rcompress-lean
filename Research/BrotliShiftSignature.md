# An exact normalized-key test for a proposed parameter

[ImageEquality](../RCompress/Formats/Brotli/Scalars/ImageEquality.lean) proves invariance of the normalized representative and uses a modular subtraction lemma to reconstruct the requested move. The theorem for the wire walker then substitutes the signed 16-bit displacement.

For a target queried repeatedly, compute its key and phase once per mode. A key mismatch rejects every parameter. A key hit still needs the prescribed phase comparison, as the false matches in [LSEquality](Data/LSEquality.csv) from [LSEqualityStudy](../LSEqualityStudy.lean) show. Neither test requires generating every transformed candidate. Reproduce with `lake exe LSEqualityStudy | cmp - Research/Data/LSEquality.csv`.
