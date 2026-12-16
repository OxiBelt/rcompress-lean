# Preserve the one-byte gap through wrappers

[ShortDecode](../RCompress/Formats/Deflate/Coupled/ShortDecode.lean) composes the spelling theorem with the byte reader and
the gzip and zlib wrapper relations. Gzip adds the actual header
length and eight trailer bytes. Zlib without a preset adds six
bytes. Comparing the same wrapper on both sides preserves a
raw size inequality exactly.

[KCDecodeStudy](../KCDecodeStudy.lean) appends four distinct follower bytes to the raw stream
and checks their recovery. Its gzip header includes extra data,
name, comment and FHCRC. The 24 shortest cases and three
spellings of byte 253 appear in [KCDecode](Data/KCDecode.csv). The statement covers
one member at a time and leaves the costs of other members
outside this comparison. Reproduce with `lake exe KCDecodeStudy | cmp - Research/Data/KCDecode.csv`.
