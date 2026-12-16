# Reserve zero for unused distance slots

## A layout with no length field

Use three distance fields. Begin with the first
target and pad unused slots at the end with zero.
Because all real copy distances are positive, reading
stops at the first zero. The five flags carry the
three possible positive-literal conditions, the last
entry's terminal status and the third record's
orientation.

[DeferredKey](../RCompress/Formats/Zstd/Reverse/DeferredKey.lean) proves that every target in a legal scanned
pattern respects the active allowance D whenever
the path's maximum required history does. D may be
strictly smaller than the format window. A radix of
D+1 therefore suffices per field. The proof does not
assume that every integer code is a legal pattern.

[UFieldsStudy](../UFieldsStudy.lean) sweeps seven allowances on 315 parses of
four sources. At allowance four, 230 remain, using
370 distance fields and leaving 320 zeroes. Reproduce
[UFields](Data/UFields.csv) with `lake exe UFieldsStudy | cmp - Research/Data/UFields.csv`. The input checks concern legal
paths and distinguish padding from a copy distance.
