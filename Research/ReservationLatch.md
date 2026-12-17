# Carry one word across reverse query boundaries

[CarryWord](../RCompress/Algorithms/Reservation/CarryWord.lean) keeps no required live word at a multiple of 64. At any other upper endpoint the cached word must be the word containing the preceding bit. Initialize it on an unaligned endpoint only. On an aligned nonempty interval load the preceding word, since the end bit itself is excluded. The fragment proof ensures the correct word remains available if more bits of it are needed.

[NRBlockStudy](../Experiments/NRBlockStudy.lean) follows synthetic contiguous partitions in [NRBlock](Data/NRBlock.csv). For 32,768 bits the 65-bit splits need 1,009 count operations and the 257-bit splits need 638, with 512 loads in either case. The proof concerns logical loads within the reverse procedure. Other users of the same physical storage require separate accounting. Reproduce with `lake exe GrowthWordsStudy NRBlock | cmp - Research/Data/NRBlock.csv`.
