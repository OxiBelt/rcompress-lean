# Early elimination by CMF, FLG and DICTID

[ReadOpening](../RCompress/Formats/Zlib/Preset/ReadOpening.lean) projects the original reader's successful result back through header parsing. A successful preset opening implies an actual supplied dictionary and four bytes equal to its complete Adler value. Conversely, without FDICT neither presence nor content of a supplied dictionary can influence the rest of the read.

The opening path can avoid all catalogue scans for bare data and malformed initial fields. The proof also justifies this for an enclosing format that does not allow presets, represented by an empty catalogue. The complete-file API treats a truncated field as failure. A packet interface with more bytes to come must keep the corresponding incomplete state.

[NCOpenStudy](../Experiments/NCOpenStudy.lean) enumerates both header octets and checks all valid bare words with and without supplied entries. [NCOpen](Data/NCOpen.csv) aggregates by the first byte. Reproduce with `lake exe CatalogueReferenceStudy NCOpen | cmp - Research/Data/NCOpen.csv`.
