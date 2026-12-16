# Select physical blocks from token-only plans

## The block decision

A [certified planner](ZstdMergePlanner.md) returns
normal token lists realizing an exact compressed
price frontier. Keep those beating the best plain
payload and add the direct plain option. The plain
schedule has the minimum possible issue count, so
this discards no efficient prices. The smaller payload
automatically fits if the input fits one block.

[MergeBlocks](../RCompress/Formats/Zstd/Reverse/MergeBlocks.lean) projects this menu onto physical block bytes
and direct issue counts. Each retained compressed
witness can regenerate its values from the starting
history. The proofs hold at any match depth and
preserve the same history allowance.

[UMenuStudy](../UMenuStudy.lean) compares seven sources, two match depths and
four widths. Of 71 selected prices, 35 are strictly
smaller than plain. Reproduce [UMenu](Data/UMenu.csv) with `lake exe UMenuStudy | cmp - Research/Data/UMenu.csv`.
The executable experiment compares prices and decoder
output. It permits different choices when several
token lists realize the same price.
