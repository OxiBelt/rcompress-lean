# Include window syntax in the price

[WindowPrice](../RCompress/Formats/Brotli/Reference/WindowPrice.lean) chooses ordinary WBITS 16 when possible and extended WBITS 10 otherwise. WBITS 16 has the shortest ordinary header. All extended values have the same header size under [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841.html#section-6), so the small extended value is a deterministic tie choice.

The model starts with empty local history and addresses a static dictionary. The selected size does not constrain prior local copies in this setting. A stream with multiple references or a decoder profile forbidding an extension requires additional constraints.

[LUWindowStudy](../LUWindowStudy.lean) records the checks in [LUWindow](Data/LUWindow.csv). Reproduce with `lake exe LUWindowStudy | cmp - Research/Data/LUWindow.csv`.
