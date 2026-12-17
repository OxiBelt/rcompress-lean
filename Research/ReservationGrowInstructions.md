# Read coded instructions without reconstructing the prefix

[ReadGrowth](../RCompress/Algorithms/Reservation/ReadGrowth.lean) keeps the existing instruction parser. Substitute the proved prior-byte observations into its inputs, then apply the checked effect result at the post-literal position. Exhaustion at exactly zero remaining length follows the category coverage rule.

The parser may pause partway through offered bits. It cannot expose a speculative byte before an accepted step. [OAReadStudy](../Experiments/OAReadStudy.lean) varies history, private output, declared remainder and available bit prefix around a two-symbol coding in [OARead](Data/OARead.csv). It compares projected output length and unread bits. Equality of the full related state follows from the theorem. Reproduce with `lake exe GrowingBankStudy OARead | cmp - Research/Data/OARead.csv`.
