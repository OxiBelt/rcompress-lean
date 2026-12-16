# Turn a distance bound into a constructive symbol

[NumericInverse](../RCompress/Formats/Brotli/Reference/NumericInverse.lean) bounds the logarithmic row chosen by the inverse and uses the decoder's independent distance resolution to prove the round trip. Its cutoff hypothesis checks the complete symbol interval, so it can be applied without walking that interval.

Several large-window probes reconstruct a distance with a forbidden symbol. Keeping that distinction in [LUReverse](Data/LUReverse.csv) from [LUReverseStudy](../LUReverseStudy.lean) prevents an implementation from treating arithmetic reconstruction as sufficient for admission. Reproduce with `lake exe LUReverseStudy | cmp - Research/Data/LUReverse.csv`.
