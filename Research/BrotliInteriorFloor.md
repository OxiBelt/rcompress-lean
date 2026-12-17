# Support lower bounds coupling two pages

[CardinalFloor](../RCompress/Formats/Brotli/Snapshots/Order/CardinalFloor.lean) uses containment in a prefix of the proposed order. Any distinct labels of a narrow page must fit in that prefix. Two narrow pages must fit in the same prefix, so the argument also applies to a duplicate-free subset of their union. This checks the shared nature of ordinal assignment.

For the concrete row, all fourteen full-support pages require four bits. The pair and the eight-label group need at least one and three. With terminal width at most three, the eight-label group must instead use four because label 8 consumes one of those positions. With terminal width at most one the pair needs at least two for the same reason. The lower bounds are therefore 60 unconditionally, 61 up to width three and 62 up to width one.

[MPMinorStudy](../Experiments/MPMinorStudy.lean) enumerates permutations using the two variable page supports and the fixed 56 units of full-support contribution. [MPMinor](Data/MPMinor.csv) records counts, minima, maxima and ties. Physical byte checks and the kernel proof are separate from this reduced census. Reproduce with `lake exe TailWitnessStudy MPMinor | cmp - Research/Data/MPMinor.csv`.
