# One reduction for exact literal writer prices

[WindowSummary](../RCompress/Formats/Deflate/Coupled/WindowSummary.lean) maintains four quantities. Count all bytes and bytes
at least 144. Update the lower and upper endpoints by the
[interval rule](DeflateWindowFeasibility.md). Merging adds
counts and intersects intervals. The proof covers equality
of the actual endpoint values, including an empty interval.

A chunk reduction needs constant state per active chunk.
Sequential work is linear in the source length, with one
constant-size combine per boundary. Independent chunk summaries
also admit a balanced reduction schedule. Bit widths of the
counts must accommodate the full input. Endpoints themselves
are bounded by 241.

[KNSummaryStudy](../KNSummaryStudy.lean) compares the sequential result with chunked summaries
at sizes from one byte to slightly larger than the input.
[KNSummary](Data/KNSummary.csv) retains infeasible windows as well as successful ones. Reproduce with `lake exe KNSummaryStudy | cmp - Research/Data/KNSummary.csv`.
