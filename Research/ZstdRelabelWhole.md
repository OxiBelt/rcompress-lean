# Preserve successful and failed series results

[WholeRewrite](../RCompress/Formats/Zstd/Catalogue/Relabel/WholeRewrite.lean) first proves equality of individual bounded frame decoders under the eligibility conditions. Concatenation then sees the same output at every prefix and the same remaining grant. The series proof connects these computations to the actual byte reader. This assertion is about successful bytes or rejection. It does not imply equality of diagnostics under distinct policies.

[NIStreamStudy](../Experiments/NIStreamStudy.lean) exercises compressed commands, checksummed plain frames and surrounding skippable frames in [NIStream](Data/NIStream.csv). The altered-checksum controls are intentionally rewritten. Both versions still fail. Use the checked single-frame gate when the operation must refuse such input before writing. Reproduce with `lake exe RelabelSeriesStudy NIStream | cmp - Research/Data/NIStream.csv`.
