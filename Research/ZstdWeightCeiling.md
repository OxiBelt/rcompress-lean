# A fourteen-byte upper certificate for the whole family

[MaximumHeader](../RCompress/Formats/Zstd/Huffman/Reduction/MaximumHeader.lean) checks this entire description at the most expensive end of the family, in hexadecimal.

```text
0d e0 1d c9 6e b2 9b ec 26 01 00 00 00 e9
```

The first byte announces thirteen following bytes. The proof uses the independent weight reader to establish a full witness, followed by the general minimum theorem. It does not require evaluating all 23,821 methods in the kernel. Fourteen bytes bounds the book only. Literal headers, actual streams and sequence bytes must be priced separately.

[KOUpperStudy](../KOUpperStudy.lean) tests readback with deterministic suffixes and a truncation in [KOUpper](Data/KOUpper.csv). Reproduce with `lake exe KOUpperStudy | cmp - Research/Data/KOUpper.csv`.
