# Realizing every scheduled action as a block transfer

[BlockRealization](../RCompress/Formats/Zstd/Templates/Schedule/BlockRealization.lean) maps the scheduling state into the tree slot with initial repeat offsets and no sequence tables. The plain branch preserves those tracks. On a mark, transmit the book unless it is already installed. The resulting tracks always carry the selected origin.

This reduced state is adequate for literal-only compressed blocks. It does not represent a general LZ match sequence or arbitrary preloaded dictionary state. Pass the full history to the specification even though the chosen commands never reference it.

[KQBlockStudy](../KQBlockStudy.lean) verifies actual block reads and the final flag in [KQBlock](Data/KQBlock.csv). An incoming index of 241 denotes absence. Reproduce with `lake exe KQBlockStudy | cmp - Research/Data/KQBlock.csv`.
