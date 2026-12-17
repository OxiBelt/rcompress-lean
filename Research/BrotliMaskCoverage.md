# A least matrix of prefix capacities

[CoverLowerBound](../RCompress/Formats/Shared/Masks/CoverLowerBound.lean) fixes the requested hit set. A candidate chooses a prefix length for each source name and each base length. It must cover the first min(requested cap, population) entries for every request. Positive maximum demand has an actual requesting witness. Its constraint forces the required prefix in every row. Zero demand gives the trivial lower bound. Summing these independent inequalities proves minimal total slots.

The proof assumes one full record per retained word and separate identities for different source names. Content interning, variable-width compression or recomputation instead of guaranteed residency change the problem. A general-purpose dictionary may also have access probabilities that make a different requested hit set more valuable.

[MHMinStudy](../Experiments/MHMinStudy.lean) chooses two nonempty lengths in each of two tables, with population pairs (2,4) and (4,2). It enumerates every combination of the four prefix lengths and directly tests all four binding requirements. The optimum and tie counts in [MHMin](Data/MHMin.csv) are independent of the pooled implementation. Reproduce with `lake exe SharedReuseStudy MHMin | cmp - Research/Data/MHMin.csv`.
