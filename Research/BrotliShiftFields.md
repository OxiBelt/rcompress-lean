# Factor a scalar into fixed tags and a residue

[ScalarFields](../RCompress/Formats/Brotli/Scalars/ScalarFields.lean) stores the top two bits of each follower verbatim. The other bits concatenate in significance order into an unsigned value. The resulting moduli are 128, 2048, 65536 and 2097152. A group with the wrong length or an unrecognized leader becomes a preserved byte string with value zero.

The model deliberately admits followers that also look like leaders. Validating continuation bytes first would remove inputs that the dictionary transform must process. A bounded implementation can keep a width tag, at most six preserved follower bits and at most 21 value bits. Passthrough on arbitrary lists is a specification convenience. The walker will supply at most four bytes.

[LSImageStudy](../LSImageStudy.lean) records the checks in [LSImage](Data/LSImage.csv). Reproduce with `lake exe LSImageStudy | cmp - Research/Data/LSImage.csv`.
