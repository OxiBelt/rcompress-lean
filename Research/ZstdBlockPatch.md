# Shortening two fields in each compressed Zstandard block

## Algorithm

Keep the block type and last flag. Copy raw and RLE
blocks unchanged. For a compressed block, read only the
[literal header and extent](ZstdLiteralAliases.md) to find
the sequence section. If that cut cannot be made, leave
the payload unchanged. Otherwise

1. Write the shortest header preserving literal meaning
   and lane layout.
2. Keep the entire literal data slice.
3. [Shorten the count](ZstdSequenceCounts.md) under the
   specified interpretation. Keep every following byte.
4. Set the block size to the new compressed payload length.

[BlockPatch](../RCompress/Formats/Zstd/BlockPatch.lean)
does not require history, a tree, a dictionary, an FSE
table or a checksum state. An indexed port can use up
to five literal header bytes and up to two more at a
checked offset in the payload. This excludes block framing
and the cost of copying or forwarding the two retained
ranges. Never read those bytes outside the declared slice.
The Lean list implementation takes linear work for the
slice and reassembly.

## Statement strength

[BlockPolicy](../RCompress/Formats/Zstd/BlockPolicy.lean)
gives an independent block relation and decoder that
parameterize only count interpretation. The first-byte
case agrees with the default. For arbitrary prior tracks,
history, output credit and context, the standard decoder
on the patched block equals the selected decoder on the
input. Both failure and the full successful result are
preserved, including repeat offsets, trees and sequence
tables. Interpret this on **properly framed input**.
Block execution itself assumes prior checking of the size
and type fields. It cannot authorize rewriting an arbitrary
inconsistent externally supplied block record.

[BlockPatchSize](../RCompress/Cost/BlockPatchSize.lean)
proves the unchanged flags, validity of the result from a
valid physical block, and total savings between zero and
three bytes. [PatchFixed](../RCompress/Formats/Zstd/PatchFixed.lean)
defines the competing encodings independently. It proves
idempotence, feasibility on accepted input and minimum
length among all default-reader spellings with the same
descriptor values, exact literal data, sequence count and
post-count bytes. Every variant normalizes to the same
image and preserves the input's interpretation. Changing
a data book, lane count or sequence parse is a different
optimization problem.

## Evidence

Run `lake exe ZPatchStudy`. The [catalogue](../RCompress/Experiments/CompactBlocks.lean)
exercises raw, RLE, fresh and reused literals, both Huffman
lane choices, six pool lengths and five sequence counts.
It independently enumerates all spelling pairs for those
sizes including the numeric-zero alternative. The results
for [800 physical blocks](Data/ZPatch.csv) agree with the
shortest spelling. Of these, 180 were already minimal,
300 saved one byte, 220 saved two and 100 saved three.
The 80 wide zero examples failed under the first-byte
policy. All examples also failed with one byte less than
required output credit. The payload of every successful
case can be checked by replay. The tests compare the two
decoders including their entropy and repeat state.

`lake exe ZPatchStudy --oracle` tries prefixes and single-bit
changes on twelve long-spelling blocks under both policies.
All [2,904 comparisons](Data/ZPatch.txt) agreed, including
405 successes and 2,499 failures. Some invalid blocks will
be shorter too. Rewriting is deliberately separate from
validation, and does not certify the bytes it forwards.
