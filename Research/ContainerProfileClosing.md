# Transfer the full layout without moving resources

[ShiftedClosing](../RCompress/Formats/Container/Profiles/ShiftedClosing.lean) tracks the decoder's footer decision separately from the rest of the profile. Equality of that decision and of the physical-ending rule leaves resource ordering, directory matching and footer-size checks unchanged. A malformed or inconsistent structure stays rejected after applying the operation to both wire and convention.

[NKClosingStudy](../Experiments/NKClosingStudy.lean) varies both interpretations, the number of whole resources, trailing padding, version and unspecified bits, and footer presence. [NKClosing](Data/NKClosing.csv) charges no payload interpretation to this structural check. Reproduce with `lake exe ProfileConversionStudy NKClosing | cmp - Research/Data/NKClosing.csv`.
