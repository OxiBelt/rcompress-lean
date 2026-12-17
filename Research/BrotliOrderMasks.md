# An order-independent prefix address

[OrdinalSet](../RCompress/Formats/Brotli/Snapshots/Order/OrdinalSet.lean) uses the original dictionary label as a bit position. The key of a list is the union of those bits. A repeated label does not change the set, and the proof of individual bit membership requires no uniqueness premise. Positions in increasing numerical order give a canonical representative of the set.

This representation lets a page describe the set of labels it needs and lets an order prefix describe which labels it covers. Their inclusion can be tested with a bitwise intersection and equality. Computing a bit from an arbitrary natural label can be expensive. The intended alphabet has at most sixteen labels, and the finite-width optimizer checks its range separately.

[MMSetStudy](../Experiments/MMSetStudy.lean) checks the canonical representative, reversal plus duplication and several different subset candidates at every mask. The data in [MMSet](Data/MMSet.csv) separate the number of masks from the number of active positions. Reproduce with `lake exe OrderGridStudy MMSet | cmp - Research/Data/MMSet.csv`.
