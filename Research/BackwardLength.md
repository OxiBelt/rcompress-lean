# Recovering an ordinary varint from the wrong end

[RFC 9841 §§4 and 8.4.11](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.11)
put two reversed varints inside the final footer. Reading
backwards recovers the directory pointer and then file size
by ordinary forward varint rules. What about the preceding
chunk-length field? It was written in forward order.
Ignoring its original spelling could put the start of the
footer in the middle of a redundant length.

## A known positive low digit

After reading both inner values and the type byte, the
expected body length x is known. It lies between 3 and
19. More generally assume 0 < x < 128. [TinyVarint](../RCompress/Core/TinyVarint.lean)
derives exactly these **forward** spellings for the
underlying varint relation, where the enclosing field
limits total length to nine bytes.

```text
[x]
[128+x] ++ j copies of 128 ++ [0]
```

Read in reverse. If the first byte is x, stop. Otherwise
it must be zero. Pass continuation bytes equal to 128
until encountering the unique final 128+x. Reject any
other octet or any attempt to read past nine. The positivity
condition is essential at both ends. For zero, the
one-byte spelling 00 is a prefix of the reversed two-byte
spelling 00 80.

[ReverseSize](../RCompress/Core/ReverseSize.lean)
proves soundness and completeness on arbitrary preceding
bytes. [BackwardField](../RCompress/Cost/BackwardField.lean)
proves uniqueness, the nine-byte cap and an eight-byte
version **if a valid spelling is promised**. Append
a synthetic 128+x to the eight-byte sample. In the
only missing case, a nine-byte field, that is exactly
the omitted byte. Shorter spellings finish before the
synthetic byte. Never use that shortcut for validation.

## Evidence

`lake exe CReverseStudy` enumerates 127 lengths for
each of nine widths, verifying the unchanged word and
all shorter prefixes and one-bit substitutions. Its
oracle tries all possible field lengths with the original
forward grammar. [All 52,578 inputs](Data/CReverse.csv)
agreed. 1,395 tests found a legal reversed word, of
which 252 had a different consumed length from the
starting example. The eight-byte method agreed on
every successful input. These are varint tests. A legal
varint alone does not imply a valid container.
