# Check a concrete prefix before packing its gap digits

The [information bound](ContainerPrefixMinimum.md) first
uses an index assigned to a vector. An actual reader is given
bytes. [PackedGaps](../RCompress/Formats/Container/PackedGaps.lean)
realizes the same bound for the promised prefix language using
a byte-level encoder.

Parse the prefix with the existing frame grammar. Extract the
content rows and walk the fixed region starts. At a start b,
verify b ≤ pointer, pointer−b < k and the exact four fixed
header bytes. Advance the start by k+3. The inverse theorem
says this succeeds with a digit vector exactly when the row
list is the independently constructed one. Then verify length
n and compare the regenerated **entire** prefix to the input
before accepting the rank.

The final comparison matters. At radix three one can replace
two one-byte empty padding chunks with a two-byte redundant
spelling of a single empty padding chunk. The resulting
length and content rows are unchanged. Reconstructing the
canonical bytes would lose information outside the promised
domain. Both conventions exercise this negative case.

## State contract and price

The saved index is below k^n. Reject larger values before
calling the total inverse. The proof `restore_iff` relates
the two option-returning functions in both directions.
`sharp` shows the byte-input encoder and a deterministic
resumer suffice exactly at the lower capacity in the
restricted domain. The actual resumer reconstructs the
prefix before using the original reader. The proof model
can return a default for inputs outside the promise. An
external checkpoint-creation API should preserve the
explicit refusal.

This version materializes the frame and regenerates the
prefix as a membership check. It uses one location check
per resource plus the initial parse and full regeneration.
The index arithmetic acts on naturals whose size can grow
linearly with the number of digits. Only the stored
checkpoint itself attains the information limit. Its
temporary construction and restoration use additional
space. No claim about arbitrary container prefixes follows.

[LPackStudy](../LPackStudy.lean) checks 3,048 prefix words
and 9,144 continuation results, including the exact first
unrepresentable index. A radix-128 case exercises indices
wider than 64 bits. Replay [the table](Data/LPack.csv) with
`lake exe LPackStudy | cmp - Research/Data/LPack.csv`.
