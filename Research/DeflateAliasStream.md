# A complete raw stream under the additional length spelling

## Representation

[AliasRecord](../RCompress/Formats/Deflate/AliasRecord.lean)
records the stored data or compressed tokens for each
block. For dynamic blocks it also retains the exact header,
including the original run spelling. Stored alignment bits
are consumed without preserving their value. Alternative
length-258 choices map to the same token.

[AliasScript](../RCompress/Formats/Deflate/AliasScript.lean)
threads the absolute bit position through the records.
The final flag ends the list. Truncation, a reserved block
type, reserved distance codes and invalid dynamic descriptions
still fail. Flattening consists of literal tokens for each
stored byte and the recorded tokens for the compressed
bodies. The independent [stream relation](../RCompress/Formats/Deflate/AliasStream.lean)
uses such a script, terminal padding shorter than eight
bits and ordinary history-constrained expansion of all
tokens. This keeps the full history semantics across
block boundaries.

`collect_iff` characterizes token-count admission and
the original byte suffix. `file_iff` additionally
requires successful expansion and output credit.
[AliasBase](../RCompress/Formats/Deflate/AliasBase.lean)
embeds every strict derivation, under either existing tree
policy. A previous read success preserves output, credit
requirements and unconsumed bytes. The converse fails at
the [extra spelling](DeflateLengthAlias.md). This is an
opt-in interpretation.

## Cost bounds

For B blocks, T tokens including stored bytes and S input
bytes, [AliasExtent](../RCompress/Cost/AliasExtent.lean)
proves 4B+T ≤ 8S. Every block costs three leading bits
and at least one more bit besides its tokens. For the
compressed forms this uses the end code and positive-width
item assumption. Each token can emit at most 258 bytes,
so output is bounded by 258(8S−4B). This simple bound
is intentionally conservative.

The executable allows at most ⌊8S/3⌋ outer steps and
deducts token credit before collecting subsequent
blocks. Then the LZ reader checks output credit as it
replays. This implementation materializes all input bits,
block records, tokens and successful output. Repeated
suffix length computations on linked lists can take
quadratic work. Carry a bit cursor when refining the
reference parser. A limit on logical match distance
does not bound allocation by this prototype.

## Reproduce

Run `lake exe DStreamStudy` for
[80 four-block files](Data/DStream.csv). Each contains
a fixed seed, a dynamic match, a stored block and a
final fixed match. Vary the dynamic alphabet, both
possible aliases when available and all eight phases
before the stored alignment. Every file has a valid
distance-one interpretation. The tests check a nonempty
suffix, insufficient history allowance, a short output
budget and all 3,340 proper byte prefixes. Exactly 16
files also pass the strict decoder. Header spelling,
bit-alignment handling and token limits are exercised
simultaneously.
