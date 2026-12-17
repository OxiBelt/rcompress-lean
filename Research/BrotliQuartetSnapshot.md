# Two masks in one machine word

[StoredMasks](../RCompress/Formats/Brotli/Segmentation/StoredMasks.lean) prepares the quartet records once and scans each projection from counter zero. Concatenate the first n marks of each scan in Shift then Ferment order. Packing the concatenation as a little-endian integer gives Shift plus 2ⁿ times Ferment. At n up to 32 the conversion to UInt64 is exact. Readback uses a width supplied by the base-word length.

The mask pair determines starts for every Shift parameter and for Ferment. It assumes a fresh word boundary. A scan starting partway through a unit would need a record conditioned on that arrival. Preserve word identity and length along with the association to the mask bank. Leading and trailing affixes are applied outside the base-word edit.

[MGRecordStudy](../Experiments/MGRecordStudy.lean) checks both layouts over 256 samples at every length 0 through 32 in [MGRecord](Data/MGRecord.csv). Counts of distinct pairs refer to that sample, leaving the exact information limit open. Reproduce with `lake exe BrotliSnapshotsStudy MGRecord | cmp - Research/Data/MGRecord.csv`.
