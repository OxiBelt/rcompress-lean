# From real arrays to a slot ledger

[SlotLedger](../RCompress/Formats/Shared/Masks/SlotLedger.lean) takes a count directly from the arrays returned by allocation. Expanding the array map reveals one contribution per word name. The row theorem then gives the sum over lengths 4 through 31 of the minimum of the corresponding demand and population. These are logical entries. Multiply by eight for retained payload bytes.

The count is taken before any binding expansion. When transferring to a storage model that copies rather than references rows, replace the count with the cost of all copies. The current accounting keeps each named source independent and omits zero-length array descriptors. Monotonicity under pointwise cap increases also permits pruning policies that cannot improve the desired budget.

[MHChargeStudy](../Experiments/MHChargeStudy.lean) mixes two small irregular row families with the built-in words, includes empty demand and forces the last request to the prescribed upper bound. It records actual pooled bytes in [MHCharge](Data/MHCharge.csv). Reproduce with `lake exe SharedReuseStudy MHCharge | cmp - Research/Data/MHCharge.csv`.
