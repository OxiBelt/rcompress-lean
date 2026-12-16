# Prove affine synthesis against the actual lead bits

[NibbleAffine](../RCompress/Formats/Deflate/Coupled/NibbleAffine.lean) checks a finite universal bit equation in the kernel.
Use the [arithmetic model](DeflateNibbleDelta.md), take exactly
eight times the tier's row length in low-order bits and compare
with the suffix of the existing bit writer. This step checks
orientation, field offsets and the treatment of each exceptional
case. A numeric match without a width would not validate zero
high bytes.

The proof then applies unpack injectivity and the
[shared-prefix law](DeflateNibbleCache.md). The theorem is
for a byte-aligned start and the final-block bit set. A
continuation block with a different phase requires a separate
composition argument.

[KNSeedStudy](../KNSeedStudy.lean) prints the exact lead hex in [KNSeed](Data/KNSeed.csv). These values can
serve as regression fixtures even when the implementation
constructs the lead arithmetically. Reproduce with `lake exe KNSeedStudy | cmp - Research/Data/KNSeed.csv`.
