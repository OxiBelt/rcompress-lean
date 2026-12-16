# Encode eligibility in the price itself

A missing width plus a nonzero extra count could masquerade as an
active price. [LearnedQuote](../RCompress/Formats/Deflate/Learned/LearnedQuote.lean) maps a field to zero **before** adding extras
when its width is zero. A copy uses the sum only when both fields
are positive. Literal prices need no adjustment. Legal DEFLATE
widths and the two band tables give the individual bounds.

For fast indexing store 256 literal entries, 256 entries indexed
directly by length minus three, and 30 distance entries addressed by
the arithmetic distance symbol. This uses 4×256 + 5×256 + 5×30 =
2,454 field bits. The separate end code belongs to the block charge.
The construction enumerates each table entry once and may be reused
over all requests with the same book. These initial arrays contain
Lean natural numbers. Physical layout is a separate refinement.

[JQuoteStudy](../JQuoteStudy.lean) checks literals and the complete distance range with cycling
lengths, then every length at five selected distances. It includes
missing fields, all-present books and the extreme distance witness.
Reproduce [JQuote](Data/JQuote.csv) with `lake exe JQuoteStudy | cmp - Research/Data/JQuote.csv`. The lookup interface assumes legal
tokens. It is unsuitable for validating an unchecked wire token.
