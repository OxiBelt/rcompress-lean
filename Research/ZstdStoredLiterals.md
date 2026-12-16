# An exact literal fee without per-label byte values

## Count a pool before the parse is known

The [support identity](WaveLiteralSupport.md) holds for every
valid parse from empty history. Classify the source once using
the one-symbol predicate u. Then every candidate literal pool
has that same classification. This works even when the search
has produced only a suffix, because prices are asserted only
for full valid parses of this source.

[LiteralState](../RCompress/Formats/Zstd/Joint/LiteralState.lean) separates the stored price for n literal bytes. With a
mixed source charge one raw byte per literal. Otherwise charge
no immediate bytes and owe min(1,n) at the end. A single byte
is stored raw but has the same price here. Add the header cost
of one, two or three bytes according to the thresholds 32
and 4,096. The immediate term is additive and the terminal
term depends only on min(n,4096), giving 4,097 counter states.
A source pass takes linear worst-case work with a single byte
of comparison state beyond the scan. It can share a traversal
already inspecting the input.

## Wire limits

[ZLiteralStudy](../ZLiteralStudy.lean) tests one-symbol and alternating inputs at every
header transition and through the full block limit. The
131,072-byte uniform pool takes four bytes. The mixed pool
would take 131,075 bytes, already too many for a compressed
block. Block admission must still account for the sequence
section and enforce the transmitted length cap.
Reproduce [ZLiteral](Data/ZLiteral.csv) with `lake exe ZLiteralStudy | cmp - Research/Data/ZLiteral.csv`.

For the seeded counterexample the same source flag would
produce three instead of two bytes. Cross-block borrowing,
preset dictionaries and a different literal coding menu
need their own invariants. This fee is for the raw and
run-length writer only.
