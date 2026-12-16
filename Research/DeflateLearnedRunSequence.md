# Construct valid interleaved streams

An ordinary source must start with a literal. For an external
preset with a positive copy count, start directly with the
first copy. With no copies emit all literals. The remaining
tail is the [partial-issue construction](DeflateLearnedRunSpread.md).

[LearnedRunSequence](../RCompress/Formats/Deflate/Learned/LearnedRunSequence.lean) proves an expansion lemma for first adding any literal
prefix to a history of zeros. Induction on remaining copies
extends this to interleaved tails. Positive seed availability
permits every overlapping copy and the literal count preserves
the desired length. A second induction keeps track of the
token types and exact count.

[JLongSequenceStudy](../JLongSequenceStudy.lean) checks the actual compressed output and its decoded
bytes at eleven widths. Three copies at width four and a preset
take 38 issues instead of 40 for the grouped placement. Reproduce
[JLongSequence](Data/JLongSequence.csv) with `lake exe JLongSequenceStudy | cmp - Research/Data/JLongSequence.csv`. The same rule would require a periodicity and
dependency proof on a nonconstant region.
