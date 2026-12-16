# Price the chosen offset value

## Keep the state, change the debit

In the [deferred machine](ZstdStoredTariff.md) a copy
closes the preceding pending count and opens the current
sequence. Change the encoded offset in that second step
to the value from the token tag. With predefined tables,
the explicit offset update price depends on its code.
The literal and match classes are independent of the
offset codes, so the pending state is unchanged.

[ChoiceTally](../RCompress/Formats/Zstd/Reverse/ChoiceTally.lean) proves this one-step property, its whole-suffix
version and agreement with the quotient tally of the
[actual commands](ZstdChoiceGrammar.md). The equality
includes final matches, which omit the entropy update,
and arbitrary pending literal counts. The algebra ignores
offset legality. Only a valid tag assignment can be used
for wire output.

## Controls

[YMoveStudy](../YMoveStudy.lean) checks six pending literal counts for 7,207
assignments. All 43,242 closures agree with direct tally.
The observed savings sum to 4,432 bits over the assignment
grid, with a maximum of four. Most of these small differences
cannot cross a byte boundary. Reproduce [YMove](Data/YMove.csv) with `lake exe YMoveStudy | cmp - Research/Data/YMove.csv`.
This independence requires the proved predefined offset
tariff. Carrying a general dynamic table can need a
different entropy state.
