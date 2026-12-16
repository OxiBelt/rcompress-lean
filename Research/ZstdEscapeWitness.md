# Three prices on the first threshold fixture

## A stronger witness on the same source

Use the [39-byte fixture](../RCompress/Experiments/HeaderThreshold.lean)
from the earlier bit-optimization study. After its thirty
leading literals the original variable-bit winner emits a
length-seven copy at distance three and two literals.
It costs 277 bits. The known shorter payload instead emits
a length-six copy at three and length three at two.

[EscapeWitness](../RCompress/Formats/Zstd/Joint/EscapeWitness.lean) replaces the final distance two by five. All source
bytes agree. At issue width four and full history the new
candidate takes ten issues, the minimum for 39 output
bytes. Its 279 bits still yield a 38-byte payload like
the 278-bit candidate, which requires eleven issues.
The shorter header is decisive. No compressed offer is
shorter by the bit-price lower bound, and the supplied
byte block costs 39 payload bytes.

## Every token path

[ZWitnessStudy](../ZWitnessStudy.lean) prints all 71 legal paths in oracle order. The two
279-bit entries attaining the fastest 38-byte payload use
final distances five and eight respectively. The columns
for history caps three and five are blank for paths requiring
more history. Reproduce [ZWitness](Data/ZWitness.csv) with `lake exe ZWitnessStudy | cmp - Research/Data/ZWitness.csv`. The kernel checks
both the unique 277-bit minimum and the new candidate at
distance five. The experimental columns cover the other
tie and the history sweep separately.

The cost model permits a whole-period rewrite at execution
time. Encoded distances and the decoder's readdressed
reads need not be identical. The saving is one **stored
byte** at the same modeled issue count.
