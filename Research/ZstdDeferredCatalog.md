# Enumerate the exact compact ledger language

## Generate by occupied length

Start with the empty pattern. Select a first distance
and four possible pairs of flags. For length two,
exclude the first distance before choosing the second,
then enumerate eight flag combinations. For length
three exclude both earlier targets before choosing
the third, and enumerate all 32 flag combinations.

[DeferredCatalog](../RCompress/Formats/Zstd/Reverse/DeferredCatalog.lean) proves this language complete in both directions.
Removing selected distances implements the distinctness
condition only under a duplicate-free alphabet.
Reversal and terminal flags are included even if they
do not change a particular observed cost.

[UCatalogStudy](../UCatalogStudy.lean) compares the generated code set with the
[canonical reader](ZstdDeferredWidth.md) for every
candidate integer through cap eight. Reproduce [UCatalog](Data/UCatalog.csv)
with `lake exe UCatalogStudy | cmp - Research/Data/UCatalog.csv`. The catalog is an enumeration oracle
for small domains and a vehicle for a counting proof.
It should not be allocated at the full window.
