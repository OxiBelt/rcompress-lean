# Which bytes must be literals

## Eliminate a dimension of the search

In a closed backward-reference stream the first appearance
of each new byte must be a literal. [LiteralSupport](../RCompress/Algorithms/Waves/LiteralSupport.lean) proves this without
assuming a non-overlapping copy. For output position i in
a copy of distance d, either the source lies in the starting
history or it is a position strictly less than i in that
copy. Strong induction gives an origin in the history.
An induction over the complete expansion proves equality
of byte support after adjoining the initial history to both
sides. Independently the literal pool is a subsequence of
the output.

Consequently the one-symbol predicate, vacuously true on
empty inputs, is identical for a closed source and its pool.
It can be evaluated once on the source in linear work and
constant additional value storage instead of tracking a
byte and a mixed flag at every search node.

## Why a preset needs attention

Starting with byte zero, emit two ones and copy three bytes
at distance three. The result contains zero and one. The
literal pool contains only one. `boundary` checks the full
case. A dictionary, older block or external operation
supplying distinct bytes can defeat this optimization.

[WSupportStudy](../WSupportStudy.lean) generates every string of up to five tokens from two
literal and three copy choices, retaining all successful
scalar decodes. Of 815 closed decodes, 704 include an overlap.
There are no closed discrepancies. With histories [0] and
[0,1] the one-symbol shortcut fails 326 and 1,057 times.
Reproduce [WSupport](Data/WSupport.csv) with `lake exe WSupportStudy | cmp - Research/Data/WSupport.csv`. Use the closed proof only when
the parser itself disallows external references. Merely
starting to price a new block does not establish that condition.
