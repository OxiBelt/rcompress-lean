# Exact optimization of the standard row family

[CompleteRows](../RCompress/Formats/Brotli/Snapshots/Order/CompleteRows.lean) uses page periods of eight times a positive power of two, plus an unpaged candidate. Periods through 1,024 words are represented explicitly. A period of 2,048 or greater covers every standard row. Powers of two are nested by divisibility, so smaller sizes cannot leave a short final page on these populations.

For each independent row the result minimizes retained ordinal, endpoint and packed representative bytes across the stated page sizes and every order of the observed distinct masks. Row descriptors, initial word bytes and scratch tables are excluded. The support-size premise is checked by the study on the actual standard data.

[MNStandardStudy](../Experiments/MNStandardStudy.lean) ran 113 subset solves with a combined 238,036 cells. The largest single table had 32,768 UInt32 entries. It checked every word and one missing position per row in [MNStandard](Data/MNStandard.csv). The extra six bytes saved over 1,330 are small relative to the solver's setup. Keep the inexpensive heuristic as a separate choice. Reproduce with `lake exe OrderPhysicalStudy MNStandard | cmp - Research/Data/MNStandard.csv`.
