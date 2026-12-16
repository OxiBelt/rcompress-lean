# Classify every legal run parse by copy count

[LearnedRunWeight](../RCompress/Formats/Deflate/Learned/LearnedRunWeight.lean) checks that length ten is the unique enabled match length
in both books. The execution budget and positive-distance rule
force each copy to use distance one. Source equality forces every
literal to be zero. Induct over the grammar derivation and charge
one for a literal or nine for a ten-byte copy.

If k copies occur, 10k bytes come from copies. The remaining
literal contribution plus the header and end fields therefore
gives 232−k bits for each [run family](DeflateLearnedRunHeader.md).
Since the whole source has at most 71 bytes, k ≤ 7. This argument
covers all valid token placements and physical program witnesses.

[JLongWeightStudy](../JLongWeightStudy.lean) independently generates strings of literal and ten-byte
tokens and checks their prices on each book. The local tilings
can assume an available seed. The unseeded root must still emit
its first literal. Reproduce [JLongWeight](Data/JLongWeight.csv) with `lake exe JLongWeightStudy | cmp - Research/Data/JLongWeight.csv`.
