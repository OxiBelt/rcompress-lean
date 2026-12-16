# Subtract the original offset charge safely

## Which amount is already paid

The compact machine charges an explicit offset of d+3
on a copy at distance d. Its extras cost the offset
logarithm. A nonterminal command also pays the
predefined offset state update. Leading literal counts
change neither part of this component. The [pending
ledger](ZstdDeferredBound.md) detects whether any
copy lies later.

[DeferredTerminal](../RCompress/Formats/Zstd/Reverse/DeferredTerminal.lean) splits that component from the token charge
and proves the remaining payment is nonnegative
for every compact position. This makes the proposed
natural subtraction safe. Subtracting a nominal
constant width would be incorrect. The update is four
bits at offset codes six through eight and five at
other codes. No update applies to the final command.

[UOffsetStudy](../UOffsetStudy.lean) checks power-of-two offset values against
eight match lengths and four suffixes. The smallest
observed remainder is zero at every tested code,
so the inequality cannot be replaced by a strict one.
Reproduce [UOffset](Data/UOffset.csv) with `lake exe UOffsetStudy | cmp - Research/Data/UOffset.csv`. Synthetic fields need
only test accounting here. Emission will require a
separate expansion witness.
