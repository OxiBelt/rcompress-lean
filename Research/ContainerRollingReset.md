# Prove that changing channels cannot discard pending claims

[RetiredDebt](../RCompress/Formats/Container/Rolling/RetiredDebt.lean) is needed because one decoder can finish producing data before the file has requested every byte. A terminal parser that still owes output cannot be discarded at a fresh stream boundary. Closure entails that no buffered byte remains owed, even when the pending list was previously in reversed order.

[OEResetStudy](../Experiments/OEResetStudy.lean) varies partial claims before and after the terminal bitstream marker in [OEReset](Data/OEReset.csv). It checks the reset decision separately from the keep decision. The two rules agree on the transferred queue potential whenever they succeed. Reproduce with `lake exe ChannelUnionStudy OEReset | cmp - Research/Data/OEReset.csv`.
