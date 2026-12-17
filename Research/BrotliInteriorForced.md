# All extreme witnesses lose to the interior

[ThreeRequired](../RCompress/Formats/Brotli/Snapshots/Order/ThreeRequired.lean) partitions all possible orders by their final width. The preceding lower bounds put each point inside one of the three dominance regions. Comparing the three known prices thus proves 136 is a global minimum without reducing all 362,880 permutations in the kernel.

The first lexicographic objective must attain (62,0). The second must attain (60,4). The conditional witness must attain (61,2), since at prior width 61 a terminal width below two is impossible. All tie choices for the specified objectives therefore lose one byte if only the first two calls are used. This lower bound is specific to the selection procedure. Other methods could find the optimal order without issuing three scalar searches.

[MPSharpStudy](../Experiments/MPSharpStudy.lean) rotates the six middle labels and swaps the initial pair, then checks the physical fields and selected order. See [MPSharp](Data/MPSharp.csv). Reproduce with `lake exe TailWitnessStudy MPSharp | cmp - Research/Data/MPSharp.csv`.
