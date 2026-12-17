# A rectangle oracle for the divisor sum

[SummaryArea](../RCompress/Formats/Brotli/Snapshots/Order/SummaryArea.lean) counts the j values in each row independently. For positive i the condition ij ≤ M is equivalent to j ≤ floor(M/i). The rectangle only needs columns through M. Appending a denominator adds a nonnegative number of cells, and a block of q consecutive denominators starting at q adds at most q times floor(M/q).

The rectangle method is deliberately quadratic at full size. Use it as a small verification oracle and retain the division sum for counting. Its equality to the optimized expression is established for arbitrary natural bounds.

[MSGridStudy](../Experiments/MSGridStudy.lean) checks 142,749 total positive pair occurrences across the selected rectangles, counting repeated cells in distinct experiments separately. See [MSGrid](Data/MSGrid.csv). Reproduce with `lake exe RangeCountsStudy MSGrid | cmp - Research/Data/MSGrid.csv`.
