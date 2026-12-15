# Joint predefined-FSE and issue search

## One accounting objective at a time

For a block-local source, use the existing [explicit predefined
sequence score](ZstdExact.md). This includes all literal bytes
at eight bits each, initial FSE states, nonfinal update widths
and extra fields. It excludes header choices, stop bits, padding
and the possible savings of a literal run. Use 131,071 as the
largest match distance with a 131,072-byte window in the strict
profile. A smaller caller allowance tightens the search.

[BitSearch](../RCompress/Formats/Zstd/Joint/BitSearch.lean) uses the [token tariff](ZstdJointTariff.md) as the coding
state in the [joint work interface](DirectPackedSearch.md).
`projection` identifies the charge of each label. `complete`
gives full price membership when the hash depth covers the
effective window and `bit_minimum` identifies its minimum
first coordinate with the older independent bit-only parser.
The joint parser can retain multiple prices where a single
minimum loses replay alternatives.

`replay` covers both direct task execution and the original
Zstandard sequence interpretation at either modeled window
rule. This uses the unmodified explicit offsets and reconstructs
the final repeat state. The selected profile has no offset-alias
optimization and assumes the source is bounded by one block.

## Evidence

[ZSearchStudy](../ZSearchStudy.lean) uses eight block-local sources and seven widths.
It compares all 13,419 short parse prices, checks the
independent minimum, replays every label and additionally
tries the entire four-way product at lengths through six.
There are 9,789 product records in that subset. The resulting
81 efficient pairs include 23 multipoint frontiers. Reproduce
[ZSearch](Data/ZSearch.csv) with `lake exe ZSearchStudy | cmp - Research/Data/ZSearch.csv`. No evidence on packed size or CPU time
is inferred from the variable score.
