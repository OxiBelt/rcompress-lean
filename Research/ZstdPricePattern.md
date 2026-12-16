# Recover reduced patterns from three flags

## Which flags remain

Keep the first two positive-literal indicators and
the terminal flag of the last retained entry. The
third literal flag is fixed to true and the order flag
to false after [normalization](ZstdPriceNormal.md).
A zero target still means that the corresponding entry
is absent. [PricePattern](../RCompress/Formats/Zstd/Reverse/PricePattern.lean) proves this is an inverse on valid,
canonical, in-range patterns.

Two histories can therefore share this representation
when their residual prices agree. The total prices
may differ because the paid amounts are separate.
The original token path determines the emitted tags.

[IFormStudy](../IFormStudy.lean) checks alphabets through eight. At that size
the reduction eliminates 9,648 detailed patterns from
the set of distinct residuals. The largest preimage
contains eight patterns in this sweep. Reproduce
[IForm](Data/IForm.csv) with `lake exe IFormStudy | cmp - Research/Data/IForm.csv`.
