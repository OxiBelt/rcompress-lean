# At most fifteen qualifying bytes per header

[MenuCapacity](../RCompress/Formats/Deflate/Coupled/MenuCapacity.lean) starts with the full list of 256 literal indices.
For a given header, mark only those that are both live and
fit in 96 bits. The proof relates a marked position to an
actual complete spelling of at most 12 bytes.

When a header contributes any marked position, the
[capacity bound](DeflateBudgetBand.md) restricts total
positive literal or length widths to 16. One is reserved
for 256. A prefix-count argument leaves at most 15 marked
literal indices. Summing per-header counts safely overcounts
any overlaps.

[KCMenuStudy](../KCMenuStudy.lean) removes individual entries from the previous catalogue.
[KCMenu](Data/KCMenu.csv) measures each loss. Deletion tests alone would only
establish necessity within this list. The union bound applies
also to a completely different choice of dynamic books. Reproduce with `lake exe KCMenuStudy | cmp - Research/Data/KCMenu.csv`.
