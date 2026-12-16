# The actual repeat-aware payload length

## Include the sequence header and the actual literal section

[ChoiceLedger](../RCompress/Formats/Zstd/Reverse/ChoiceLedger.lean) combines [the tagged quotient tally](ZstdChoiceTally.md)
with the [closed-block literal fee](ZstdStoredLiterals.md).
The tag substitution preserves sequence counts and output
bytes. A legal expansion and forward assignment therefore
satisfy the sequence writer's packing premise. The existing
single floor division applies without introducing an
alignment state. The offer updates repeats to the terminal
state of the actual chosen assignment.

## Real-frame controls

[YCostStudy](../YCostStudy.lean) serializes every offset spelling from the short
binary enumeration as a compressed block, with the fixed
six-byte frame header. It directly decodes 7,207 frames
in Lean and compares the payload length to the rounded
price. Only ten payloads beat plain storage, all at
length nine. Reproduce [YCost](Data/YCost.csv) with `lake exe YCostStudy | cmp - Research/Data/YCost.csv`.

This counts assignments rather than distinct inputs or
Pareto solutions. No block above the transmitted size
limit is licensed by this arithmetic result. Test the hard
cap before emitting a long payload. Keep terminal repeat
state visible if another block can read it.
