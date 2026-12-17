# Sixty exact mask keys

[MaskAddresses](../RCompress/Formats/Brotli/Segmentation/MaskAddresses.lean) decodes the three mixed-radix labels to a canonical prefix and completes the last byte with class zero. Last-byte independence reduces the reconstruction certificate to 125 prefix cases. The resulting table covers a set of cardinality 60 using exactly 60 entries. Removing any duplicate would violate that cardinality. This proves injectivity without taking uniqueness as an input.

Use the six-bit address for comparing masks or selecting a table row. The four unused values in a six-bit field have no semantic interpretation. An external address should be checked before indexing, while addresses produced by the classifier already carry a range proof.

[MFInsideStudy](../Experiments/MFInsideStudy.lean) checks each representative, its seven readbacks and the number of input codes mapping to it in [MFInside](Data/MFInside.csv). This layer guarantees flags only. Reproduce with `lake exe BrotliTilesStudy MFInside | cmp - Research/Data/MFInside.csv`.
