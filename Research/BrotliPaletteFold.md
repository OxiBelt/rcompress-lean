# A resumable one-pass ordinal builder

[SinglePass](../RCompress/Formats/Brotli/Snapshots/SinglePass.lean) folds the single-step constructor over the stamp list. The state at a split contains the current dictionary, output labels and accumulated comparison charge. A resumed call uses the original absolute cap. Resetting the cap or the dictionary partway through the row would break either the bound or the previous labels.

The reference keeps the emitted labels as an array of natural numbers until it knows their final width. This is a one-pass discovery and labeling algorithm. Packing is a later stage. Peak storage includes the temporary array and any retained input list. The theorem does not claim in-place packing under a growing code width.

[MKOnceStudy](../Experiments/MKOnceStudy.lean) compares each partial execution, including all endpoint splits, with an uninterrupted run. It checks table content, rank order and accumulated cost in [MKOnce](Data/MKOnce.csv). Reproduce with `lake exe PaletteDiscoveryStudy MKOnce | cmp - Research/Data/MKOnce.csv`.
