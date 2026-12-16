# Exact payload and direct-issue tradeoffs

## Specify the objective in physical terms

[StoredSearch](../RCompress/Formats/Zstd/Joint/StoredSearch.lean) uses the [actual section writer](ZstdStoredPrice.md)
and admits all token paths expanding to the requested input,
all allowed whole-period dependency rewrites and every valid
issue partition at the requested width. The goal counts bytes
and issues. No recurrence or greedy schedule appears in it.

Any accurate additive machine with a complete answer can
supply a fine frontier. Floor its first coordinate, preserve
the second and [prune again](../RCompress/Algorithms/Waves/PriceProjection.lean).
A discarded fine price has a no-larger survivor under the
projection, even when flooring creates a tie. This gives
exact minimality for full-depth search, with no need to
retain eight residual bit alignments at each node.
Bounded search preserves actual sizes and replay.

## Baseline comparisons

[ZStoredStudy](../ZStoredStudy.lean) enumerates legal paths on eight inputs and three
widths, using the actual sections and the earlier verified
direct plan per path. All 2,991 path evaluations agree
with the solver's price sets. In seven cases even the
smallest payload retained by the variable-bit solver is
seven bytes while the physical solver finds three. These
uniform-source examples use an all-literal run-length
section. On 15 periodic bytes at width eight two efficient
prices survive. Reproduce [ZStored](Data/ZStored.csv) with `lake exe ZStoredStudy | cmp - Research/Data/ZStored.csv`.

This goal excludes oversized-block rejection, alternate
literal encoders, repeat offsets, alternate sequence tables
and frame escape modes. Pricing compressed candidates first
makes the omissions explicit. A shorter payload does not
imply faster native decoding.
