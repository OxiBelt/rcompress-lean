# Shortest Zstandard literal header spellings

Hold fixed the literal type, regenerated and compressed
sizes and the choice of one or four streams. These fields
determine where the sequence section begins and how to
interpret the literal data. A writer can sometimes change
only the width and its tag. Preserve the original packed
literal data, including any transmitted Huffman description.

## Rule

[LeastLiterals](../RCompress/Formats/Zstd/LeastLiterals.lean)
uses the [existing encoder](ZstdLiterals.md) but proves
coverage for every transmitted header, even before checking
that its claimed sizes fit a real compressed block.

| Kind | Condition | Minimum bytes |
|---|---|---:|
| Raw or RLE | Regenerated count below 32 | 1 |
| Raw or RLE | 32 through 4,095 | 2 |
| Raw or RLE | Larger representable count | 3 |
| Huffman, one stream | Both fields fit ten bits | 3 |
| Huffman, four streams | Larger field below 1,024 | 3 |
| Huffman, four streams | Larger field 1,024 through 16,383 | 4 |
| Huffman, four streams | Larger representable field | 5 |

The four-stream case also requires both sizes at least
six by [verified correction 7297](VerifiedErrata.md).
Actual payload validation can impose stronger bounds.
For RLE the transmitted extent is one byte, regardless of
regenerated size. A one-stream header cannot acquire the
wider four-stream size fields merely to extend its range.

[LiteralAlias](../RCompress/Cost/LiteralAlias.lean) proves
minimality and the two-byte upper bound on the improvement
from an arbitrary legal spelling of the same values.
[LiteralCut](../RCompress/Formats/Zstd/LiteralCut.lean)
locates the full declared extent without requiring a tree
or a literal pool. On a successful cut, the ordinary reader
is exactly a limit test followed by a decode of that slice
and return of the remaining bytes. A failed cut cannot
conceal a successful literal decode. The cut alone says
nothing about the validity of the entropy payload.

## Checks and costs

Run `lake exe ZAliasStudy`. Direct radix formulas enumerate
every raw and RLE header through count 4,095, six larger
counts and a grid of packed and regenerated sizes near the
coded transitions. [Results](Data/ZAlias.csv) give 9,214
semantic headers and 17,936 spellings. Of those spellings,
8,530 cost one additional byte and 192 cost two. For packed
lengths at most 64 the test also checks exact slicing with
a nonempty tail and rejection one byte short. These are
syntactic tests, independent of whether a dummy payload
is a valid Huffman stream.

A future indexed reader can decode the header from up to
five bytes, check the extent against the remaining block,
then jump to the count. This constant-width argument does
not apply to the list prototype's traversal and physical
copy of the declared region. Changing an internal header
requires updating the enclosing block size.
