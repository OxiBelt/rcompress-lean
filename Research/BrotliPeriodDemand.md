# Relaxed width from distinct page labels

[SupportPrice](../RCompress/Formats/Brotli/Snapshots/Order/SupportPrice.lean) reuses the support lemma from the nine-label counterexample. Intersect a page's requirements with the n-bit alphabet, count distinct labels and ask how many bits would fit them in consecutive positions starting from zero. Under admission all observed labels are counted. The resulting width is attainable for a single page without any assumptions about other groups.

The relaxation can be strict because all pages must ultimately use the same order. Two singletons with different labels each ask for width zero, although only one can get the first position. The proof keeps this failure as an exact counterexample. Use the relaxation to reject losers. Returning it as an actual layout charge could silently underallocate.

[MQCardStudy](../Experiments/MQCardStudy.lean) constructs empty pages, identical supports, rotating singletons and mixed requirements with repetitions. [MQCard](Data/MQCard.csv) compares each bound to exhaustive minimum and maximum prior sums. Reproduce with `lake exe ScreenOffersStudy MQCard | cmp - Research/Data/MQCard.csv`.
