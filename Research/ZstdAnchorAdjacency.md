# Translate the offset obstruction into token adjacency

## A token-local test

The anchor always remembers the last requested distance
first. With distinct first and second slots it preserves
that inequality. A zero-literal request after another
copy therefore fails the [exact scan](ZstdAnchorAttainment.md)
precisely when the two distances coincide.

An initial request with zero preceding literals would
invalidate that translation. It cannot be legal from
empty byte history since positive copy distance would
exceed the available bytes. [AnchorAdjacency](../RCompress/Formats/Zstd/Reverse/AnchorAdjacency.lean) uses this observation
to remove the initial exception. Empty parses and
literal-only suffixes pass automatically.

[YChainStudy](../YChainStudy.lean) exhausts all 2,047 binary strings through
length ten, all parses and the associated forward
assignments. Exactly 14,385 of 14,801 parses attain
the predicted bit charge. Reproduce [YChain](Data/YChain.csv) with `lake exe YChainStudy | cmp - Research/Data/YChain.csv`.
The test requires only the immediately preceding token's
copy distance. At this point it certifies offset cost,
without an assumption about the best parse.

## Scope of a potential fast path

A parser that never produces adjacent equal-distance
copies can use one predicted trace for terminal cost.
A required terminal history, preset byte dictionary
or inherited equal first two slots needs a separate
argument. A parse containing the adjacency can have
the same rounded price despite missing the bit floor.
