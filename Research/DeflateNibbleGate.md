# Validate the whole lead after classification

[NibbleGate](../RCompress/Formats/Deflate/Coupled/NibbleGate.lean) separates an origin guess from recognition. Read the
selected bytes using bounded access. If the result is a valid
origin, reconstruct the entire 11-, 12- or 13-byte lead from
the [packed image](DeflateNibbleSeeds.md). Compare its length
and every byte. On mismatch return a miss with the original
input still available to the ordinary parser.

The proof uses prefix reconstruction and the independent
classifier equation with arbitrary suffixes. A short input
cannot equal the full expected lead. Prefix freedom follows
from the deterministic result on a common input.

[KNGateStudy](../KNGateStudy.lean) checks truncations and single-bit neighbors in [KNGate](Data/KNGate.csv).
A large fraction give the original guess. Skipping the exact
comparison would silently change header semantics. Do not
equate a template miss with invalid DEFLATE. Reproduce with `lake exe KNGateStudy | cmp - Research/Data/KNGate.csv`.
