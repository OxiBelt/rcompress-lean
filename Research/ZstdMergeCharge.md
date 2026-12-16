# Emit a strictly smaller payload for every obstruction

## Sandwich the actual wire price

The original price is bounded below by the
[predicted price](ZstdAnchorPayload.md). The token
fold lowers that prediction by at least the
[rounded saving](ZstdMergePrepend.md). The folded parse
is normal, so the predicted trace realizes the new
price exactly. [MergeCharge](../RCompress/Formats/Zstd/Reverse/MergeCharge.lean) chains the three inequalities.
With d deleted copies this saves at least

    d + floor(d/8) + amount(old count) − amount(new count)

payload bytes against every old assignment. The proof
also constructs a sound group offer, including the new
repeat triple, unchanged literal tree and updated
sequence tables. A caller must still enforce the block
payload limit. The result leaves the terminal history
free.

## Check against fixed-parse optima

[UChargeStudy](../UChargeStudy.lean) enumerates 78,952 assignments on inputs of
length seven through eleven over two symbols. For
each of the 1,672 changed parses it compares emitted
bytes against every old assignment and decodes the new
frame. A total of 1,692 commands disappear. The price
falls by 3,398 bytes relative to the best fixed-parse
choices. Two cases meet the lower bound exactly.
Reproduce [UCharge](Data/UCharge.csv) with `lake exe UChargeStudy | cmp - Research/Data/UCharge.csv`. Totals count parses rather
than independent source files.

The result rules out pricing all assignments of an
obstructed parse when a compatible domain also admits
its fold. A restricted match search may omit that
fold and requires a separate completeness argument.
