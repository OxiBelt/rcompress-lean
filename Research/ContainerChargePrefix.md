# Price a copied header without interpreting its dictionary list

The [617-byte entry bound](ContainerEntryLimits.md) covers
full structural interpretation. For a preliminary output
budget check, the requested quantity is much smaller.
Let

- d be the total width of the directory pointer and copy-length varints,
- C be the number of bytes copied into the directory,
- L be the declared original chunk length, and
- t be the original length field's width.

Then the next directory entry is d+C bytes ahead.
For the raw codec the charge is **L+t−C**. The copied
data covers the t-byte length and exactly the remainder
of the chunk header. All nonraw codecs put their charge
in a varint immediately after the type and codec bytes.
There is no need to parse the following references to
learn that number.

[FeePrefix](../RCompress/Formats/Container/FeePrefix.lean)
and [PriceCopy](../RCompress/Formats/Container/PriceCopy.lean)
derive these rules from the ordinary grammars, including
redundant encodings and all four codecs. Two leading
varints need at most 18 bytes. Add at most 9 bytes for
the original length, one for the chunk type, one for
the codec, and 9 for the declared charge. This gives
38 bytes. If the codec is raw, the parser finishes by
byte 29. The reference sampler requests up to 38 bytes
regardless of the path through this prefix.

[PriceHint](../RCompress/Formats/Container/PriceHint.lean)
proves that every interpreted entry yields the same
charge and total stride. Require a stride between 5
and 617, at least the number of consumed bytes, and
no greater than the remaining region. [EarlyEntry](../RCompress/Cost/EarlyEntry.lean)
checks a false positive with an invalid content type.
The price alone can neither validate the directory nor
certify a local entry.

## Tests

`lake exe CQuoteStudy` varies the pointer, copy length
and original length widths from one through nine and
tries every uncompressed-size width in each nonraw case.
For the size fields the fixtures select the largest
representable value for each width. All [20,412 cases](Data/CQuote.csv)
give the same charge and next position as full entry
interpretation, including arbitrary trailing bytes.
The consumed column counts grammar bytes, not clipped
sample volume. A separate 617-byte maximum-size directory
entry reaches 38 consumed bytes and skips most
of the record.

This is attractive for long reference lists, especially
when full verification will be skipped on refusal.
For five-byte entries an independently fetched 38-byte
window can still waste most of its input. Reuse of
neighboring samples is a separate scheduling concern.
