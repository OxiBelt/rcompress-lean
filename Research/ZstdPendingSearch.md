# Fewer delayed coding states during search

## Run the simulation inside the dynamic program

Instantiate the [relaxed order](JointContextDominance.md)
with the pending comparison at each earlier position and
the independent direct continuation order. Supply the
[explicit-offset filter](ZstdJointOffsets.md) to the
[circular parser](JointContextRing.md). Validate the block
length and width guards before applying the theorems.

[PendingParser](../RCompress/Formats/Zstd/Joint/PendingParser.lean) provides a test interface with a mandatory equivalence
proof. This permits changing the cost of the comparison without
changing any logical ordering decisions. The initial version
uses every literal count. `equivalent` compares the final
efficient prices with the full original solver on the same
graph. `delivered` proves the actual price and direct output
of new witnesses, which may differ from the earlier ones.

## Controls and costs

[ZParserStudy](../ZParserStudy.lean) uses a full-history diagnostic store to count each
intermediate row, including the final answer row. Both sides
use the same admissible edges. The 15 small controls retain
326 labels versus 3,231, with 1,054 and 5,058 successor
extensions respectively. The complete price sets agree and
all 21 selected labels replay. Reproduce [ZParser](Data/ZParser.csv) with `lake exe ZParserStudy | cmp - Research/Data/ZParser.csv`.

Fewer extensions do not account for the extra price probes
needed by the new comparison. A call at position i can still
evaluate i+1 pending labels on each side. The test is best
viewed as a correctness baseline for faster implementations.
A block size or width outside the contract returns no row
and must be handled by a caller.
