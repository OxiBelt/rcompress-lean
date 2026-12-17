# Sharing immutable packed arrays

[PooledRows](../RCompress/Formats/Brotli/Snapshots/PooledRows.lean) generalizes pooling to arbitrary verified row representations. It computes caps with the previous bounded scatter, allocates one immutable bank per name and returns a common empty representation for an unrequested word list. The empty-bank proof holds independently of its bytes. No unrequested source words need to be classified.

Keep the reference to that bank separate from the per-binding transformation array. A physical memory saving requires reusing the bank. Copying rows at every attachment can preserve the output yet violate the intended payload accounting. Unused names still have descriptors, which are excluded from the payload metric.

[MKAliasStudy](../Experiments/MKAliasStudy.lean) compares cell recovery at four lengths and four within-row addresses in [MKAlias](Data/MKAlias.csv). It includes irrelevant requests outside the allocation range. The file parser still enforces its own name constraints. Reproduce with `lake exe PaletteSharingStudy MKAlias | cmp - Research/Data/MKAlias.csv`.
