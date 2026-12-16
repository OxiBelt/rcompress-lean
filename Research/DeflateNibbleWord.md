# Canonical codes by subtraction

[NibbleWord](../RCompress/Formats/Deflate/Coupled/NibbleWord.lean) derives the shortcut from the canonical numbering in
[RFC 1951 §3.2.2](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.2).
There are no shorter positive widths, so the base at four
is zero. Before index i at most 15 earlier symbols can have
width four. Their count is min(15,max(0,i − a)). On a live
literal this is the relative index. At 256 it is exactly 15.

The proof composes across the literal list. It includes the
empty list and the compulsory terminator. A port can discard
the expanded canonical table for this family. [KNPairStudy](../KNPairStudy.lean) compares
the ordered word stream to the ordinary payload writer and
decodes it with an extra bit in [KNPair](Data/KNPair.csv). Reproduce with `lake exe KNPairStudy | cmp - Research/Data/KNPair.csv`.
