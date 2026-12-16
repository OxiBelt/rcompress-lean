# Choose an admissible window with minimum output size

[WindowChoice](../RCompress/Formats/Deflate/Coupled/WindowChoice.lean) supplies a source-driven selection certificate.
Use the reduced range to detect a miss. Otherwise compare the
two residuals and break ties toward the lower start. This is
a constant-work finalization after a linear source scan.
The size proof uses the same payload term on both sides.

A compact window gives 12 bytes on a singleton. An intermediate
window gives 13, which can also be globally minimal. The
[byte optimum](DeflateByteOptimum.md) lets [KNChooseStudy](../KNChooseStudy.lean) compute
the exact singleton penalty in [KNChoose](Data/KNChoose.csv). General dynamic headers
may do better for other sources as well. The selection theorem
only compares the consecutive four-bit family. Reproduce with `lake exe KNChooseStudy | cmp - Research/Data/KNChoose.csv`.
