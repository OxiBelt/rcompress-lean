# Translate between the opposing Shared Brotli footer conventions

[FlagInvolution](../RCompress/Formats/Container/Profiles/FlagInvolution.lean) addresses the inconsistency between [RFC 9841 §8.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.1), [§8.4.11](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.11) and the last ordering rules in [§8.4.12](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.12). The first two read bit two as indicating a footer. The last ordering rules invert it. The existing default follows the main format. There was no RFC 9841 entry in the 2026-12-17 errata snapshot.

Use this conversion only between explicitly selected conventions. A consumer committed to one interpretation should keep it fixed. Automatic fallback after rejection can change the meaning of an input and is outside the conversion theorem.

[NKFlipStudy](../Experiments/NKFlipStudy.lean) checks the XOR by four against direct bit observations in [NKFlip](Data/NKFlip.csv). High bits are transported verbatim, including values a canonical writer would clear. Version violations remain violations. Reproduce with `lake exe ProfileConversionStudy NKFlip | cmp - Research/Data/NKFlip.csv`.
