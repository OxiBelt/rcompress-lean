# Two trainings suffice for every spelling assignment

## Objective

Fix an LZ token list in the DEFLATE range. Optimize the
number of bits in a **dynamic body**, including the end
marker and extra bits. Permit arbitrary valid literal and
distance books and either reading of length 258 under the
[experimental compatibility grammar](DeflateLengthAlias.md).
The normal encoder still uses symbol 285. The result
below includes every assignment of the two encodings to
individual copies. It excludes tree headers, the block
tag, padding and any change to the parse.

## Why two cases cover exponentially many assignments

Let m be the number of 258-byte copies. For fixed books
each such copy has the same two possible literal/length
prices. Its distance is unchanged. This includes the
case where one code is absent. Replacing every occurrence
by the same cheaper available form never increases cost.
Thus any competing book and spelling assignment first
reduces to one of two **uniform** assignments.

1. Train normally using 285 for those copies.
2. Train as if their lengths were 257, so the trainer
   sees 284 and the same five extra bits in the price.
   When emitting these copies write offset 31 for 258.
   A genuine 257 uses offset 30. Only the histogram
   and the price can use the proxy length.

[AliasDelegate](../RCompress/Formats/Deflate/AliasDelegate.lean)
uses a history of 32,768 bytes as an existence witness
for the package-merge theorem on syntactically in-range
tokens. Shortening a match may make a subsequent distance
unavailable with the original history. No proxy output
is used to justify original replay.
[AliasModes](../RCompress/Formats/Deflate/AliasModes.lean)
proves correspondence of both modes to real events and
exact equality of the proxy prices. [AliasTrain](../RCompress/Algorithms/AliasTrain.lean)
proves that selecting the smaller result attains the
minimum over all competing bodies. Each selected book
has a complete-profile header and the body reader
reproduces the original output and suffix with enough
credit. Ties return the ordinary writer.

## Sharing work

[AliasLearn](../RCompress/Cost/AliasLearn.lean)
cancels the common distance bill and ordinary extra
fields. Compare the two literal path costs after
adding 5m only on the alternate side.
[AliasReuse](../RCompress/Formats/Deflate/AliasReuse.lean)
proves that the only changed symbols are 285 events and
that the new transmitted count is the old count capped
at 285. [AliasProfile](../RCompress/Algorithms/AliasProfile.lean)
implements this change by adding the final bin to the
preceding one and dropping the last entry if present.
The training frequency of 284 includes its existing
uses for lengths 227 through 257.

[AliasLearned](../RCompress/Formats/Deflate/AliasLearned.lean)
trains the distance code once. A zero 285 frequency skips
the second literal training entirely. Otherwise run
package-merge on both bounded histograms. Keep only the
winning book for body emission. The resulting mode,
literal and distance lengths, and bits agree exactly
with the proof reference. This uses at most two literal
trainings of at most 286 symbols and one of at most 30
distances, each at depth 15. Reuse the [package-merge
workspace](PackageMerge.md) across calls. This list
prototype extracts separate event lists, uses linear
indexing for some queries and retains the original
tokens for emission. A port can tally both arrays and
track high-water marks during one pass, with storage
for the parse or a replayable input.

## Lean experiment

`lake exe DTrainStudy` checks the optimized and reference
choices, both vectors of code widths, the histogram
identity, actual optimal length, strict acceptance and
compatible decoding with a 13-bit continuation. The
[60 workloads](Data/DTrain.csv) combine six literal
histograms with ten pairs of distance-one match counts.
The alternate wins 18 times. Nine ties stay strict.
The four-literal case with frequencies 2, 3, 5 and 8,
seventeen genuine 257s and one 258 gives 185 bits
versus 184. For 128 equally frequent literals, 128
genuine 257s and eight 258s the gap is eight bits.
These are body lengths. Headers may change the conclusion
and a decoder can reject the opt-in spelling.
