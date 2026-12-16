# Relate learned witnesses to actual block syntax

Fix a transmitted dynamic header and the two codebooks it describes.
The grammar in [LearnedFrontier](../RCompress/Formats/Deflate/Learned/LearnedFrontier.lean) uses the final block tag, that exact header,
the independent token body and an end symbol. Expansion uses the
requested dictionary. The final ignored alignment has fewer than
eight bits. Its contents need not be zero in this relation. The
writer supplies a canonical zero-filled member of the family.

Use [RFC 1951 §§3.2.3–3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.3)
for the block and match rules. This study uses the complete-tree
profile and the ordinary length mapping. It does not search for
alternative headers here. The stream proof handles a byte-aligned
start and a single final block.

[JWireStudy](../JWireStudy.lean) appends a three-byte suffix and checks that the stream
reader preserves it for every possible final alignment pattern on
the tested blocks. The literal-only family fills three alignment
lengths missing from the initial corpus. Reproduce [JWire](Data/JWire.csv) with
`lake exe JWireStudy | cmp - Research/Data/JWire.csv`. Carry any residual bit position explicitly when embedding a
nonfinal block in a larger stream.
