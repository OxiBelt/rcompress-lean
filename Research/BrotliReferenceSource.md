# All real first static addresses fit the selector

[AddressCeiling](../RCompress/Formats/Brotli/Reference/AddressCeiling.lean) asks for actual context-zero lookup in the compiled dictionary. With no prior output the address is the LZ prefix length plus one plus the zero-based static ID. Each of at most 64 dictionaries contributes at most 32,768 base words times 255 transforms. The prefix adds at most 2^62−16. The sum is below the chosen wide ceiling.

The decoded word bound permits up to 510 affix bytes in addition to the base word. Empty transformed results remain possible in the source relation. Emitting a final singleton block will require strictly positive output. [LUSizeStudy](../LUSizeStudy.lean) models combinations arithmetically in [LUSize](Data/LUSize.csv), without allocating the hypothetical maximum prefix. Reproduce with `lake exe LUSizeStudy | cmp - Research/Data/LUSize.csv`.
