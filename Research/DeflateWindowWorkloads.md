# A literal-only minimum can miss a four-byte match

[WindowStudy](../RCompress/Formats/Deflate/Coupled/WindowStudy.lean) proves the negative case using the independent overlap
equation. The fixed spelling spends three framing bits, eight
literal bits, eight length bits, five distance bits and seven
end bits. It occupies 31 bits. Even the smallest aligned
header and paired body require 11 + 129 + 1 bytes.

[KNResultsStudy](../KNResultsStudy.lean) retains separate Pareto sets per input in [KNResults](Data/KNResults.csv).
Minimize wire bytes, scalar steps, bits to first output and
additional static table bytes. The illustrative scalar model
counts a stored byte copy as a step, a fixed literal or end
as a step, and a paired loop iteration as a step. The
counterexample match counts the three token or end decisions
and 258 scalar copies. These units ignore unequal instruction
mix and cache behavior.

First output assumes a stored block waits for its header and
one byte, a fixed block for framing and its first symbol,
and the paired path for the entire lead and first payload
octet. This is wire availability, excluding the source scan.
The 163 data bytes are incremental for the pair method.
Compiled text and the shared baseline are outside the model.

For deployment, keep match proposals available and add this
route where the input already has a narrow alphabet or where
the additional reduction can be combined with existing work.
One outlier can invalidate a whole interval. Compare block
splits or another writer on that workload. Reproduce with `lake exe KNResultsStudy | cmp - Research/Data/KNResults.csv`.
