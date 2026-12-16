# Verify a canonical seven-byte offset record

## Fixed width

At D = 131,071 the [integer layout](ZstdDeferredPack.md)
has capacity 32 times 131,072 cubed, exactly 2^56.
[DeferredWidth](../RCompress/Formats/Zstd/Reverse/DeferredWidth.lean) serializes it in seven little-endian bytes.
This is an internal parser record. The distance cap
belongs to its context and is required for reading.
Nothing changes in transmitted Zstandard bytes.

The reader checks the length before decoding fields.
It requires distinct targets, checks the active range
and re-encodes to reject unused flags, high values and
gaps in the target list. The inverse theorem includes
any legal scan inside the allowed history budget. Seven
bytes measure the serialized offset component, excluding
all other fields, references and object alignment.

[UWidthStudy](../UWidthStudy.lean) exhausts small code spaces and tries eight
values at the full distance limit. Of 41,480 inputs,
14,460 are accepted. Six- and eight-byte variants
all fail. Reproduce [UWidth](Data/UWidth.csv) with `lake exe UWidthStudy | cmp - Research/Data/UWidth.csv`. The maximum
case in the experiment is sampled. The formal
acceptance proof is universal.
