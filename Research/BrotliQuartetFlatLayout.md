# One load or three

[CompactQueries](../RCompress/Formats/Brotli/Segmentation/CompactQueries.lean) packs a paired transition in the low thirteen bits and the twelve variable marks above it. The flat array stores 625 UInt32 entries. Index it once, split at bit thirteen, then reconstruct the forced prefix. The proof covers every original byte quartet by composing the canonical projection with exact table readback.

| Layout | Logical table bytes | Indexed reads per full record |
| --- | ---: | ---: |
| Split | 1,215 | 3 |
| Flat | 2,500 | 1 |

Each layout improves a different axis. The model assumes a table constructed once and used repeatedly, and excludes classification and reconstruction from the read count. Keep both choices available to later implementations. Alignment, cache behavior, instruction costs and the frequency of queries needing only one projection remain open.

[MFFormStudy](../Experiments/MFFormStudy.lean) cross-checks 8,750 mark queries over both layouts in [MFForm](Data/MFForm.csv), including the largest packed value observed. These values are table payloads, independent of the compression wire representation. Reproduce with `lake exe BrotliTilesStudy MFForm | cmp - Research/Data/MFForm.csv`.
