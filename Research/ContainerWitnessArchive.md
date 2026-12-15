# Zero-credit witnesses with exact admission thresholds

## Why these files count

[Wire syntax](ContainerDirectoryWitness.md) alone does not imply
validity as an archive. [WitnessArchive](../RCompress/Formats/Container/WitnessArchive.lean) reconstructs the entries, proves
directory equality including copied byte spellings, checks ordering,
and proves footer closure in both interpretation profiles. The footer
is last even under the policy permitting subsequent padding.

The resource proof executes each raw empty item in order. The final
directory and footer add no resources. The visible result is a list of
exactly m empty byte strings and no decoded credit is used. In
particular an empty total content size need not mean an empty list of
resources. `emptyResources` lifts this to arbitrary packetizations and
the optional early checker. `threshold` proves acceptance if and only
if the chunk cap is at least the directory extent. Necessity uses
determinism of frame parsing and the actual directory chunk.

## Checks and interpretation

[KValidStudy](../KValidStudy.lean) splits immediately before and inside the nine-byte field
and at directory closure. It tests one below, exactly at, and one
above the required body cap, against both readers. It also changes
one byte at each of four selected boundaries. These edits are an
experiment. They do not imply every alteration is rejected.
Reproduce [KValid](Data/KValid.csv) with `lake exe KValidStudy | cmp - Research/Data/KValid.csv`.

The family isolates input-dependent variable storage. It still has m
resource descriptors, m entry addresses, validation work and a result
collection with m records. A future implementation should exercise
its own limits on these dimensions independently of output credit.
The witness does not bound working memory by the returned payload.
