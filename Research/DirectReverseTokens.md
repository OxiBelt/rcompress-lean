# Canonical suffix labels for whole parses

## Compute only at token boundaries

A literal applies one capacity step. A match applies the
[reverse quotient update](DirectReverseJump.md). In both
cases the new profile represents the same incoming count
obtained by moving the forward occupancy through that token
and then evaluating the old profile. `compose` in [ReverseTokens](../RCompress/Algorithms/Waves/ReverseTokens.lean)
proves this for all valid token streams, arbitrary valid
suffix profiles and all positive bounded occupancies.

By [uniqueness](DirectReverseOrder.md) the backward answer
must equal the profile computed on the complete rebased
byte list. The [direct choice theorem](DirectPolicy.md)
then characterizes its closed price by existence of any
admissible operand program and schedule. No decoder is
needed to form these two numbers. Validity of each candidate
must still follow from the source relation.

`monotone` permits replacing a profile by a better one before
any common legal prefix. If a bit price depends on a coding
state, that state must be preserved or separately compared.
A lower local issue count alone does not authorize discarding
a cheaper representation.

## Evidence and use

[DBackTokenStudy](../DBackTokenStudy.lean) tests seven parses at twelve widths and five controls
for the distance ceiling. There are 4,380 cut comparisons and
9,940 projected incoming states. Of 420 profiles, 196 have
positive saving room. Reproduce [DBackToken](Data/DBackToken.csv) with `lake exe DBackTokenStudy | cmp - Research/Data/DBackToken.csv`. The zero
and small ceiling controls also check total arithmetic outside
the permitted history region. One constant-work transfer is
needed per token. A right-to-left parser can share suffix
results where an online forward encoder cannot see the future.
