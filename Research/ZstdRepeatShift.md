# Separate token distances and offset values

## Preserve both meanings of a copy

A token carries the actual source distance and match length.
An offset value is its encoding under a particular repeat
history. [RepeatShift](../RCompress/Formats/Zstd/Reverse/RepeatShift.lean) groups the literal counts with the requested
distances and strips tags from literal positions. A
[forward run](ZstdOffsetRealization.md) implies the original
distance-request realization relation, including the exact
terminal repeat triple. Conversely a realized assignment
supplies exactly one tag per copy. Fill literal positions
with zero and recover the full tagged path.

Filling has total fallback behavior on arbitrary lists.
Only a verified assignment has length alignment and the
inverse property. Treating a malformed assignment as
an extra zero-valued offset is never sound. Token witness
recovery by zipping tags with tokens is proved on valid
runs.

## Controls

[YTokenStudy](../YTokenStudy.lean) uses independent token enumeration on all 1,023
binary sources through nine bytes. The 4,811 paths give
7,207 assignments with 2,008 paths admitting multiple
spellings. There are 2,396 assignments using at least one
repeat. Each tagged path verifies both directions of the
state calculation. Reproduce [YToken](Data/YToken.csv) with `lake exe YTokenStudy | cmp - Research/Data/YToken.csv`.

A later decoder schedule can operate on the actual
distances alone. The encoder needs the offset tags and
their exact final repeat state to reconstruct the wire.
