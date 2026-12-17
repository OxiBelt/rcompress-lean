# Twelve states replace an exponential oracle

[CountGrid](../RCompress/Formats/Brotli/Snapshots/CountGrid.lean) uses a row of twelve natural numbers indexed by the pending Shift and Ferment counters. Start with twelve ones for the empty suffix. For each new length write every entry from a sum over distinct children in the preceding row. Array accesses stay within bounds by preservation of the two counter ranges.

A forward evaluation needs the previous and current rows, or 24 logical natural-number slots. Each cell sums at most five child counts, so the recurrence takes linear many additions in the length. Bit operation costs grow with the counts, and the structurally recursive reference need not reuse its stack. The upper bound concerns the explicit two-row schedule. Storing all rows for inverse ranking is a separate space choice.

[MIGridStudy](../Experiments/MIGridStudy.lean) counts previous-row reads as well as the fresh and maximum counts in [MIGrid](Data/MIGrid.csv). The first three transitions read 12, 19 and 25 entries. Later transitions use 28. Reproduce with `lake exe MaskLanguageStudy MIGrid | cmp - Research/Data/MIGrid.csv`.
