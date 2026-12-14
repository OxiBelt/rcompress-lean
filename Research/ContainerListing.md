# Listing content spans from directory bytes

Assume an accepted layout with a physically last footer.
The [direct directory reader](ContainerDirectoryJump.md)
returns either no directory or the original ordered entries.
Each copied header includes both the chunk-length field
and the content header before the payload. Let P be the
recorded chunk offset, L the decoded chunk length,
D the number of copied bytes, and H the number left
after removing the length field from that copy.

[DirectoryRow](../RCompress/Formats/Container/DirectoryRow.lean)
parses the length and then requires the entire H-byte
remainder to be an exact content header. Check H ≤ L.
The original payload begins at P+D and has L−H bytes.
Using the shortest spelling of the length in this
calculation gives an incorrect offset when the original
spelling was redundant.

[DirectoryList](../RCompress/Formats/Container/DirectoryList.lean)
proves that parsing the copies recovers the full parser's
content rows in order. [DirectorySlice](../RCompress/Formats/Container/DirectorySlice.lean)
relates every slice to the actual bytes at the addressed
offset. [DirectoryVolume](../RCompress/Cost/DirectoryVolume.lean)
proves the intervals fit inside the input and do not
overlap. The list of headers and encoded payload slices
equals the complete projection of the layout. The sum of
raw lengths and declared uncompressed sizes over the rows
equals the decoder's full output charge. Include metadata,
repetitions and hidden resources.

This is an index of **encoded** content. A dependent or
continued stream may need earlier chunks, dictionaries
and integrity checks. Returning those slices as decoded
resources would be incorrect. Keep absence of a directory
separate from an empty directory.

## Tests and use

Run `lake exe CListStudy`. The [46 cases](Data/CList.csv)
cover both footer conventions. Four cases reported no
directory. The other 42 recovered 2,434 entries and
2,337,694 bytes of encoded slices. One example has a
directory before the data and a redundant header spelling.
Its empty payload begins at offset 21. In the 244-byte
annotated file, nine content entries store 66 encoded
bytes and declare 56 decoded bytes.

The reference program reads the index, recovers rows
and then materializes all slices as an independent check.
A caller interested only in selected intervals can defer
that final operation. Retain the owner array and an ordered
row list. The query cost before slicing depends on the
directory and its copied header bytes, separately from
content lengths. Check address arithmetic before forming
slices in a fixed-width implementation.
