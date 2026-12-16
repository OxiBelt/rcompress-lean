# Recover every reached ledger from its pattern

## The image of a valid scan

Start with the empty pattern and the empty pending
list. Induct on the token sequence using the
[commuting transition](ZstdDeferredTransition.md).
[DeferredFold](../RCompress/Formats/Zstd/Reverse/DeferredFold.lean) proves the resulting pattern is valid, expands
to the complete pending list, and is recovered by
reading that list. Thus replacing list equality by
pattern equality gives exactly the same equivalence
on scanned suffixes.

The executable pricing fold uses the original
per-token charging equation on the expanded pattern.
The compact update yields the next state and the
amount already paid stays exact. This is a
representation proof. It does not count the cost of
expanding fields inside this prototype.

[UFormStudy](../UFormStudy.lean) enumerates five choices per token through
length six. There are 19,531 input strings and two
starting histories per charge check. At length six,
11,760 of the 15,625 strings reach three entries.
Reproduce [UForm](Data/UForm.csv) with `lake exe UFormStudy | cmp - Research/Data/UForm.csv`.
