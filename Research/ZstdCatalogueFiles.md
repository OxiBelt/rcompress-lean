# Distinguish source format from numeric identity

[SourceFormat](../RCompress/Formats/Zstd/Catalogue/SourceFormat.lean) implements two source constructors. A formatted file is interpreted by the [dictionary grammar](ZstdDecoder.md) for the selected repeat-offset rule, including entropy tables. Raw content has the eight-byte minimum of [RFC 8878 §5](https://www.rfc-editor.org/rfc/rfc8878.html#section-5). A raw source may have an external numeric label supplied explicitly by an application. No part of that label is parsed from the content. Use zero when no label was arranged. This external convention is outside the file grammar.

The same initial bytes may occur in a raw buffer and a malformed formatted file. Require the format choice with the out-of-band source. Never silently reinterpret a failed formatted parse as raw content. The two repeat checks remain separate as recorded in the [errata review](Registry.md).

[NHSourceStudy](../Experiments/NHSourceStudy.lean) includes seven- and eight-byte boundaries, the largest unsigned ID and a number just outside the field, with and without magic. [NHSource](Data/NHSource.csv) uses deliberately invalid formatted controls. Later studies exercise valid formatted files. Reproduce with `lake exe CatalogueInstallStudy NHSource | cmp - Research/Data/NHSource.csv`.
