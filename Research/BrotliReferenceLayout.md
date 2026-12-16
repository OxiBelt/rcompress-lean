# Count the serialized dictionary as well as the payload

[TableExtent](../RCompress/Formats/Brotli/Reference/TableExtent.lean) measures [RFC 9841 §5](https://www.rfc-editor.org/rfc/rfc9841.html#section-5) dictionary bytes separately from the compressed stream. The four fixed bytes comprise the two signature bytes and the two outer table counts. A present binding section costs one count, two bytes per pair and a context flag plus 64 optional entries.

The recipe charge is four fixed bytes, serialized nonterminal affix items, three bytes per operation and two bytes per stored parameter. The prefix length field remains explicit so a lower bound applies to every accepted spelling. Counting just the canonical encoder output would not suffice.

[LVLayoutStudy](../LVLayoutStudy.lean) records the checks in [LVLayout](Data/LVLayout.csv). Reproduce with `lake exe LVLayoutStudy | cmp - Research/Data/LVLayout.csv`.
