# Separating symbol support from the size cap

[TableMenu](../RCompress/Formats/Zstd/Huffman/Alternating/TableMenu.lean) implements the remaining-mass test with signed inputs. Negative one consumes one unit and receives special placement. Smaller signed values fail. Zero may occur before mass is exhausted. No count may follow exhaustion.

Structural admission guarantees an encodable sequence of two-state updates. It does not imply that the count bytes and encoded payload fit the tag. The quote therefore checks their sum against 128 and adds the tag only after that check.

Case two at accuracy six with 255 weights is a useful rejected trial. [KMSpecStudy](../KMSpecStudy.lean) distinguishes the admission and final write columns in [KMSpec](Data/KMSpec.csv). Reproduce with `lake exe KMSpecStudy | cmp - Research/Data/KMSpec.csv`.
