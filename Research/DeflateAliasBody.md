# Optimal length spellings for an entire Huffman body

Fix the dynamic trees and LZ token sequence. Keep the
[compatibility profile](DeflateLengthAlias.md) explicit.
[AliasBody](../RCompress/Formats/Deflate/AliasBody.lean)
defines a body as a list of valid events followed by
an end code. Each event has positive bit length. The
executable reader uses a bound on token steps and recovers
the exact token list and unconsumed bits. Although a copy
can have two spellings, a single input cannot have two
accepted tokenizations with different stopping positions.

[AliasInflate](../RCompress/Formats/Deflate/AliasInflate.lean)
combines the token semantics with bounded LZ replay. A
budget of k permits at most k tokens plus one end code.
Each copy must fit the effective window and available
history, and regenerated output must fit the credit.
Earlier ordinary body reads retain their result and
suffix. The list reader materializes the tokens. It is
a comparison baseline for future fused execution.

## Separability

[AliasPick](../RCompress/Algorithms/AliasPick.lean) proves
that applying the [local choice](DeflateAliasPrices.md)
at each item gives a globally shortest body in the stated
problem. All other tokens keep their usual spellings.
The end marker is unchanged. [AliasTotals](../RCompress/Cost/AliasTotals.lean)
derives the exact saving on a sequence that is already
spellable under the ordinary rule.

```text
number of length-258 copies × saving for this book
```

A length-258 copy emits exactly 258 bytes. The saving
is bounded by nine times their count in bits. The
bound excludes dynamic header changes. In particular
it is not an optimum over smaller matches, alternative
trees or other ways of partitioning the input.

## Reproduction

`lake exe DBodyStudy` uses the three extremal alphabets
and a one-byte history containing 65. Emit zero through
six copies of length 258 at distance one. Enumerating
all choices gives [261 assignments](Data/DBody.csv).
Every assignment preserved the exact output and 13-bit
suffix under the additional reading. The ordinary parser
accepted 15 assignments. All nonempty cases must fail
with a zero window, without a history seed, or one byte
below the required credit. The test also rejects every
proper bit prefix of every chosen minimum.

At six copies the book favoring 284 yields 57 to 111
bits, the book favoring 285 yields 27 to 141 bits, and
the book lacking 285 has a single 43-bit spelling. Each
produces 1,548 bytes. These are unrounded body lengths.
The cost of serializing an entire stream can also depend
on alignment before subsequent stored blocks.
