# Price the transfer work of a physical chunk

[TransferLedger](../RCompress/Formats/Container/Rolling/TransferLedger.lean) supplies a cost observer separate from the fast reader. It may replay the operation to determine a charge. A port can count the quantities inside the original operation. Raw content charges its own declared length but requires no compressed-channel extraction. Padding preserves the debt, and valid closure leaves none.

The inequalities concern committed interval reads and rear reversals. Header parsing, dictionary assembly, checksums, early literals, bit retries and the cost observer itself remain outside them. [OEFeeStudy](../Experiments/OEFeeStudy.lean) includes keyed metadata, a partial literal delivery, wholly pending raw output in a compressed stream and a hidden source in [OEFee](Data/OEFee.csv). Reported read and turn counts sum three schedules per row. Reproduce with `lake exe ChannelUnionStudy OEFee | cmp - Research/Data/OEFee.csv`.
