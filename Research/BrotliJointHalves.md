# Reduce every adjacent field pair in one packed operation

[StripePairs](../RCompress/Formats/Brotli/Segmentation/StripePairs.lean) proves the mask identity by induction on the number of field pairs. It extracts the even fields directly and the odd fields after a right shift. Bits outside the specified region are cleared by the mask. The wider receiving fields satisfy the carry bound.

The logical stage uses two AND operations, one shift and one addition, assuming the periodic mask is available. The integer length is explicit. Counting these as four native instructions would require hardware-specific evidence.

[MCFieldsStudy](../Experiments/MCFieldsStudy.lean) records the checks in [MCFields](Data/MCFields.csv). Reproduce with `lake exe BrotliPhasesStudy MCFields | cmp - Research/Data/MCFields.csv`.
