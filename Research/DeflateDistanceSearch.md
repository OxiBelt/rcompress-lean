# Reproduce the extreme distance tree search

## How the example was found

Seek 27 different prices on 27 chosen symbols. Omit
three of the thirty symbol numbers and omit one of
the prices one through 28. Pair the two remaining
lists in order. A symbol's necessary word width is
its assigned price minus its extra fields. Reject
a missing or overlong width and check the Kraft sum.

[DistanceSearch](../RCompress/Formats/Deflate/Learned/DistanceSearch.lean) constructs these templates and verifies the
selected assignment. With omitted symbols 25, 27,
29 and omitted price four, the resulting vector is the
[complete extremal book](DeflateDistanceWitness.md)
with a trailing zero. The omission of at least one
of symbols 28 and 29 is an experimental preference
for constructing a price and decoder-reach example.

## Search record

[JSearchStudy](../JSearchStudy.lean) starts with 4,060 omission triples for each
of 28 possible price holes. Of the 113,680 initial
pairs, 21,952 pass the restriction on the two final
symbols. Of those, 21,144 have legal individual
widths, 2,096 do not exceed the Kraft budget and 24
fill it exactly. Sixteen exact cases omit price three
and eight omit price four. Reproduce [JSearch](Data/JSearch.csv) with `lake exe JSearchStudy | cmp - Research/Data/JSearch.csv`.

This census covers the indicated ordered templates.
Other trees can add unused prices, reorder active
symbols or use more than 27 active leaves. The separate
universal upper bound makes the exhibited diversity
optimal without assuming optimality of this search
strategy.
