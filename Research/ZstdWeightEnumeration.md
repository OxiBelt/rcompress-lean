# Enumerating signed normalized counts without missing holes

[CountSupport](../RCompress/Formats/Zstd/Huffman/Alternating/CountSupport.lean) recursively chooses the next signed count from −1 and 0 through the remaining mass. The absolute value determines the mass debit. Decreasing the slot counter guarantees termination even for internal zeros. On exhaustion the only suffix is empty. This excludes arbitrary trailing zeros.

Positive one and reserved negative one differ in the spread procedure, so collapsing their signs would remove real competitors. A list with only one active symbol can still pass the mass grammar. The separate description validity predicate checks multiplicity.

[KMShapeStudy](../KMShapeStudy.lean) gives counts with holes, reserved cells and multiple symbols in [KMShape](Data/KMShape.csv). Reproduce with `lake exe KMShapeStudy | cmp - Research/Data/KMShape.csv`.
