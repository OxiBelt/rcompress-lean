# Five octets in a fixed internal order

## Make the storage contract explicit

The [state key](ZstdPackedPosition.md) is a natural rank in
a 40-bit vector. [KeyOctets](../RCompress/Formats/Zstd/Joint/KeyOctets.lean) assigns each octet by division and
reduction modulo 256. Combining by multiplication and
addition in the other direction reconstructs the original
value and recovers every octet. An individual internal
record has exactly five byte positions.

The chosen little-endian order is internal to this research
representation. It changes no Zstandard bitstream. Every
five-byte vector maps to a number, while only keys from a
valid encoder are known to identify the intended state.

[ZWordStudy](../ZWordStudy.lean) emits the first and last rank in each width-128
region, with five decimal octets per record. All 74 controls
match a separate shift-and-mask expression. Reproduce [ZWord](Data/ZWord.csv)
with `lake exe ZWordStudy | cmp - Research/Data/ZWord.csv`. In future native code avoid an eight-byte
unchecked read at the end of a five-byte row. The proofs
below use exact storage lengths and bounded indexing.
