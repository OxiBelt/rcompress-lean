# Removing irrelevant presets by the declared key

[AcceptedFile](../RCompress/Formats/Zlib/Preset/AcceptedFile.lean) keeps the parsed numeric identifier separate from the bytes being decoded. The proof reads the original four-byte field to identify the matching ID and the exact remainder. It does not treat the ID as proof that a given history is available or sufficient.

The payload includes all raw bytes, the ignored high bits of the last raw byte and the full output checksum. There is no free suffix in this API. Since the trailer is exactly four bytes, a successful raw length is the remaining length minus four. This gives a query budget before decoding.

[NCDemandStudy](../Experiments/NCDemandStudy.lean) checks correct, unknown, duplicated and ambiguous identifiers. [NCDemand](Data/NCDemand.csv) distinguishes the number of matching dictionaries from the output classification. Reproduce with `lake exe CatalogueReferenceStudy NCDemand | cmp - Research/Data/NCDemand.csv`.
