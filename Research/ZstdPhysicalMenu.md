# Emit a shrinking payload or a plain block

## A short admissibility filter

[PhysicalMenu](../RCompress/Formats/Zstd/Joint/PhysicalMenu.lean) offers a plain action using the shortest available
raw or run-length block. Each retained [compressed price](ZstdPhysicalBlock.md)
is offered only if it strictly saves payload bytes. Comparing
payload sizes is sufficient because both block headers have
length three. The strict inequality also implies the hard
block-size bound. Raw and run-length blocks leave prior
entropy tables, repeat offsets and literal context unchanged.

Each action has an explicit modeled direct execution. The
plain action uses [the supplied output](WavePlainIssues.md)
as its bytes. This separates output-issue accounting from
raw reads, broadcast and entropy work. A downstream decoder
still has to perform that work.

## Examples

[ZEscapeStudy](../ZEscapeStudy.lean) spans six inputs, widths four and eight and history
budgets zero, eight and 32. It checks both last-block flags
for each admitted action and verifies the emitted length
with the block reader. The 36 menus contain 36 plain and
14 compressed actions. For the 28-byte case, the smallest
block with adequate history takes 19 bytes against a plain
size of 31. Reproduce [ZEscape](Data/ZEscape.csv) with `lake exe ZEscapeStudy | cmp - Research/Data/ZEscape.csv`.

A storage-only objective could now pick the smallest.
Keeping the actions as a menu permits a separate Pareto
test with the direct execution cost.
