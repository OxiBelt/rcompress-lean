# Bound the scanner's work and current input bytes

[ScanCost](../RCompress/Formats/Brotli/Scalars/ScanCost.lean) charges one unit per paired group, including the failing one, and the full shorter remaining suffix for the first-only equality check. It charges no suffix for all-groups mode. Fixed-size modular arithmetic is abstracted. On the ASCII examples in [LTWork](Data/LTWork.csv) from [LTWorkStudy](../LTWorkStudy.lean), a mismatch at zero-based position i costs i+1 paired tests in all-groups mode.

The eight-byte bound describes the current two groups. It excludes the input buffers, container overhead and the stack or allocations of an executable implementation. These are work and data bounds under the stated model. Reproduce with `lake exe LTWorkStudy | cmp - Research/Data/LTWork.csv`.
