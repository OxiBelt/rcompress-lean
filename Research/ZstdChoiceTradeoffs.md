# Embed the explicit-offset frame frontier

## A constructive inclusion

For every copy at distance d, choose d+3 even when
the incoming history offers a shorter alias. [ChoiceTradeoffs](../RCompress/Formats/Zstd/Reverse/ChoiceTradeoffs.lean)
proves by induction over expansion that these values
form a forward assignment. Retagging the corresponding
sequence groups is the identity. Every original
compressed byte-and-issue witness therefore has the
same physical price in the enlarged domain, including
its exact decoder plan. The plain side is shared.

The covering theorem now gives, at full match depth,
a selected assignment with weakly smaller coordinates
for every feasible explicit frame. A coordinate may stay
equal. This is inclusion of possible choices followed by
Pareto coverage. It carries no claim about planning time
or the cost of producing an assignment.

## Controlled experiment

[YTradeStudy](../YTradeStudy.lean) varies the two run lengths independently from
four through seven, uses widths two, three, four and
eight, and queries four budgets starting at the issue
floor. Of the 256 rows in [YTrade](Data/YTrade.csv), 147 show a one-byte
gain and 109 tie. The strict counts by width are 41,
38, 35 and 33. Sixteen gains occur at the issue floor.
Reproduce with `lake exe YTradeStudy | cmp - Research/Data/YTrade.csv`.

These rows intentionally stress repeat value one. They
are correlated budgets of a small family. Do not use
their frequency as an expected rate on unrelated data.
For a future compressor, exposing the assignments is a
different choice from committing to the expanded solver
for every input.
