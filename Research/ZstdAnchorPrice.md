# Bound a complete offset trace

## Move the anchor independently of the tags

Emit the [local minimum](ZstdAnchorAlias.md), then
update the anchor using the requested distance alone.
The envelope theorem puts every reachable state around
the updated anchor. Induction gives pointwise lower
bounds on every offset value. An explicit encoding of
each request gives a pointwise upper bound.

[AnchorPrice](../RCompress/Formats/Zstd/Reverse/AnchorPrice.lean) lifts these comparisons to the actual predefined
tariff. The final command only pays its logarithmic
extra field. Earlier commands also pay the state update,
which falls from five bits to four at code six. The
logarithm increases at that point, so the sum remains
monotone even though the update alone is not.

## A counting pattern

[YRateStudy](../YRateStudy.lean) exhausts request words of lengths zero through
four over five distances and two literal counts. It
includes requests without prior byte support to isolate
history transitions. At each length n there are 10^n
words. The number of valid predicted traces and the
number reaching the lower bit bound both follow 9^n
on this sample. At length four the largest deficit is
eight bits. Reproduce [YRate](Data/YRate.csv) with `lake exe YRateStudy | cmp - Research/Data/YRate.csv`.

A lower bound on transmitted offset bits is useful for
screening. It needs a separate conversion through byte
rounding before deciding physical dominance.
