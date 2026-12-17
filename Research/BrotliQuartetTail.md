# Padding the classifier safely

[PaddedQuartets](../RCompress/Formats/Brotli/Segmentation/PaddedQuartets.lean) establishes the padding contract before choosing a table layout. The recursion removes four bytes at a time. Only the final nonempty quartet can need padding. Each flag depends on the counter before the associated byte is processed, so suffix extension cannot change earlier flags.

Rewriting has a different dependency. A partial unit can be completed by the extra zero, changing a retained output. In particular the three bytes 65,65,192 at Shift 64 give a kernel-checked counterexample to rewrite-then-trim. Preserve the original length and pass it to the edit stage. For an input split across chunks, postpone padding until the logical word ends. An outgoing counter after padding need not be valid for a later chunk.

[MGBlockStudy](../Experiments/MGBlockStudy.lean) compares both pad placements over 256 seeds and lengths 0 through 31 in [MGBlock](Data/MGBlock.csv). The absence of observed rewrite failures for Ferment and Shift 1 does not justify a general rewrite rule. Reproduce with `lake exe BrotliSnapshotsStudy MGBlock | cmp - Research/Data/MGBlock.csv`.
