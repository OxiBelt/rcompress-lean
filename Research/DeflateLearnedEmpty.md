# Stop at an absorbing empty suffix ring

An empty row alone is insufficient. A copy may span it and reach
another row. A completely empty bitmap excludes every such
connection. [LearnedEmpty](../RCompress/Formats/Deflate/Learned/LearnedEmpty.lean) shows that all offers then vanish and that
pushing an empty result keeps the bitmap zero. This induction
requires a positive distance from the terminal position. An empty
source must still emit its terminal label and block overhead.

[JEmptyStudy](../JEmptyStudy.lean) trains on a single literal and supplies an unsupported
prefix followed by an allowed tail. Depth zero prevents copy
rescues. The actual row count agrees with the lesser of the source
length and tail length plus 258. The tail column is the requested
amount, clipped to input size when constructing the source. Some
boundary probes coincide after clipping. Reproduce [JEmpty](Data/JEmpty.csv) with
`lake exe JEmptyStudy | cmp - Research/Data/JEmpty.csv`. The formula is an experimental check on this family.
The general theorem establishes equivalence and a source-length
work bound.

A future parser can return an empty frontier at exhaustion and
still try another book or block type. Empty output is a separate
case. Scanning the full 258-bit horizon is conservative for books
with many absent lengths.
