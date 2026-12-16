# No frame frontier change through nine bytes

## An exact small-input dispatch rule

A compressed payload that strictly improves on plain
cannot encode a uniform source. A run block costs at
most one payload byte there. With empty starting
history every output value comes from a literal, so a
nonuniform source needs at least two distinct literals.
The stored literal section consequently costs at least
three bytes.

At length nine or less, at most five bytes remain for
sequences while beating plain. The
[command budget](ZstdCommandBudget.md) allows at most
one command. The [one-command theorem](ZstdSingleChoice.md)
gives an explicit offset with the same size and schedule.
Plain blocks cover all other cases. The reverse direction
uses the [constructive inclusion](ZstdChoiceTradeoffs.md).

[EarlyParity](../RCompress/Formats/Zstd/Reverse/EarlyParity.lean) proves equal Pareto prices for the fixed frame
grammar, positive width and full match depth. The
representative bytes and final repeat history may differ.
An implementation can skip alias branching in this
specific terminal comparison. Applying the rule to
nonterminal blocks or an external dictionary would need
further reasoning.

[YNoLossStudy](../YNoLossStudy.lean) checks all 1,023 binary strings through length
nine at widths three and eight. The 2,046 requests
produce 2,052 efficient prices with twelve compressed
representatives. Equality leaves room for compression.
Reproduce [YNoLoss](Data/YNoLoss.csv) with `lake exe YNoLossStudy | cmp - Research/Data/YNoLoss.csv`.
