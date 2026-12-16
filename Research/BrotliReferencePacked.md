# Serialize the threshold dictionaries exactly

[ExactFileSizes](../RCompress/Formats/Brotli/Reference/ExactFileSizes.lean) prepends 2,097,241 zero bytes as the LZ dictionary. These fit the ordinary prefix profile even though the final static address will require an extended stream. Four bytes are necessary and sufficient to spell this prefix length. The binding section uses 130 bytes with the context map disabled.

The file-size proof works component by component. The executable check in [LVPacked](Data/LVPacked.csv) from [LVPackedStudy](../LVPackedStudy.lean) constructs and reparses both actual byte arrays. Neither fixture is stored as a multi-megabyte repository blob. Reproduce with `lake exe LVPackedStudy | cmp - Research/Data/LVPacked.csv`.
