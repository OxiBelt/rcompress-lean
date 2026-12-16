# A shortest generator for each repeat requirement

## Recover exactly the prescribed state

Start from the [one-copy finisher](ZstdLastSubstitution.md).
For a nonidentity tag the target itself names the operation.
For an identity tag, first look for equal bound neighbors.
That operation normalizes directly to identity. With no
such pair choose any bound coordinate and project to
identity by a leading literal. The all-open target uses
no tokens at all.

[DemandSynthesis](../RCompress/Formats/Zstd/Reverse/DemandSynthesis.lean) verifies reconstruction, domain preservation and
the exact resource formula. The construction needs no
fallback value. In particular it works even if the target
uses only a subset of the distance alphabet. The path
uses t copies and e literals, where t counts fixed fields
and e is the [mandatory extra step](ZstdIdentityDebt.md).
Its source span is 3t+e.

## Compare the two generators

[YMakeStudy](../YMakeStudy.lean) checks entire catalogs through twelve distinct
distances. At size twelve 7,969 states consume 24,384
tokens versus 42,042 with [the first generator](ZstdCompleteDomains.md).
The corresponding nominal lengths are 69,360 and 89,856
bytes. The largest new witness uses four tokens and ten
bytes. Reproduce [YMake](Data/YMake.csv) with `lake exe YMakeStudy | cmp - Research/Data/YMake.csv`.

This is a compact way to generate proof and test fixtures
for all reachable requirement states. It optimizes their
token representation. It does not optimize compressed
wire bytes for a given source.
