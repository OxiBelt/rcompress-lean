# Test a paused state with a three-byte suffix

[CompletionTest](../RCompress/Formats/Brotli/Scalars/CompletionTest.lean) pads the generated group to four bytes with matching inert one-byte groups. These preserve any running row. A complete three-byte unit has a 16-bit payload and can demand any specific parameter under the signed interpretation.

Two different prefix masks have some field on which they disagree. The same suffix pair then forces different answers. Both final words are seven bytes long, so varying lengths or out-of-range dictionary sizes cannot explain the separation.

[LTSeparationStudy](../LTSeparationStudy.lean) records the checks in [LTSeparation](Data/LTSeparation.csv). Reproduce with `lake exe LTSeparationStudy | cmp - Research/Data/LTSeparation.csv`.
