# Preserve merge credit through preceding commands

## Earlier prices

[Accumulated credit](ZstdMergeSaving.md) reserves a
directed gap for the entropy states. Extending both
lists by the same earlier command cannot increase the
sum of the new fee and the remaining gap beyond this
reserve. The proof separates the empty-tail case so
that both sides use the same terminal rule.

[MergePrepend](../RCompress/Formats/Zstd/Reverse/MergePrepend.lean) inducts over an arbitrary prefix. If d commands
disappear, the bit saving is at least 9d. Rounding after
initialization and termination saves at least
d + floor(d/8) whole bytes. The amount field is monotone
in command count and contributes its exact reduction.

## Check the thresholds

[UPrefixStudy](../UPrefixStudy.lean) evaluates 28 combinations with up to 32,511
preceding commands. A two-copy merge from 128 to
127 or from 32,512 to 32,511 commands saves two bytes
in the displayed examples. A nine-copy merge removes
eight commands and guarantees nine bytes before any
field reduction. Reproduce [UPrefix](Data/UPrefix.csv) with `lake exe UPrefixStudy | cmp - Research/Data/UPrefix.csv`.

These long prefixes exercise only the abstract price
fold. Validation of byte history, block size and offset
assignments belongs to the subsequent transformation
proof.
