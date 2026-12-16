# A six-bit body beats every two-bit body

[TinyWitness](../RCompress/Formats/Deflate/Coupled/TinyWitness.lean) defines a single-block spelling through the existing
[learned writer](../RCompress/Formats/Deflate/Learned/LearnedBlock.lean).
It quantifies over a complete header and any valid token stream
expanding to exactly one byte with empty history. The expansion
forces one literal. No solver appears in the definition.

For literal 253, use eight consecutive positive widths of three
at 249 through 256 and a zero distance width. They fill the
literal tree. The header includes two long zero runs, two direct
threes and a six-entry repeat. For the two-unit-leaf competitor
use direct zero at positions 254 and 255 and a one-bit distance.
The [lower bounds](DeflatePairMetadata.md) make both comparisons
exact.

| Spelling | Header | Payload | Block bits including framing | Bytes |
|---|---:|---:|---:|---:|
| Eight live literals including EOB | 84 | 6 | 93 | 12 |
| Two unit leaves | 93 | 2 | 98 | 13 |
| Training baseline | 115 | 2 | 120 | 15 |

[KCWitnessStudy](../KCWitnessStudy.lean) also invokes the independent fixed-book header optimizer.
Its 93-bit header on the trained books gives 98 bits including
the two payload bits and framing. This isolates the loss from
choosing a book before pricing its header.

For an encoder search, admit unused leaves when the header
benefit covers their payload penalty. Compute a total block
price and preserve both bit and rounded-byte objectives. The
existence proof concerns one very small dynamic block. It gives
no frequency estimate for such improvements on longer inputs.
[KCWitness](Data/KCWitness.csv) contains all three full costs. Reproduce with `lake exe KCWitnessStudy | cmp - Research/Data/KCWitness.csv`.
