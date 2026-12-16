# Tag input occurrences without changing the order

## Preserve the original tie behavior

Tag each proposal with its position in the source
list. The preference reads only the original candidate.
The [key](WavePreferenceKey.md) ignores the tag too.
[PreferenceTicket](../RCompress/Algorithms/Waves/PreferenceTicket.lean) proves that removing tags commutes with every
insertion and with the entire right fold. Two occurrences
with the same index in a fixed tagged input must also
have the same value.

The tag permits reconstructing which copy of a repeated
input survived. Using the ordinal as a secondary score
would change the contract. The prototype stores an
unbounded natural. A bounded implementation can use
the proved index range after checking its batch size.

[HIndexStudy](../HIndexStudy.lean) appends a complete second copy of each input
list and checks the exact projection. Every survivor
comes from the later copy, consistent with the original
fold direction. At the largest sample there are 260
positions. Reproduce [HIndex](Data/HIndex.csv) with `lake exe HIndexStudy | cmp - Research/Data/HIndex.csv`.
