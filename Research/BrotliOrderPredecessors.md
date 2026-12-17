# Removing a final label by address

[EarlierSubset](../RCompress/Formats/Brotli/Snapshots/Order/EarlierSubset.lean) reuses the earlier strict-decrease theorem from the probe-order study and proves the list interpretation for natural label indices. XOR with a single bit is sound here precisely because the bit is present. For an absent bit the same operation could increase the mask.

Store the last assigned label first in the witness. Removing it leaves an ordering of the earlier set. Conversely prepending it to any witness for that earlier set gives a legal reverse order. This is the complete decomposition needed to optimize over all permutations.

[MMReduceStudy](../Experiments/MMReduceStudy.lean) compares exact deletion, reordering and index recovery against direct lists in [MMReduce](Data/MMReduce.csv). The last column records cases where putting the removed element at the head changes the original order. Reproduce with `lake exe OrderGridStudy MMReduce | cmp - Research/Data/MMReduce.csv`.
