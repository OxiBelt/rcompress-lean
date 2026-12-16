# Compose savings across changing entropy states

## Keep the state reserve

For a shorter summary X and the original Y, require
that the bits of X plus the directed gap from X to Y
plus nine times the number of removed commands fit
inside the bits of Y. Also require both command lists
to be defaultable and agree on emptiness. The last
condition keeps the initial-state exception aligned for
a common preceding command.

[MergeSaving](../RCompress/Formats/Zstd/Reverse/MergeSaving.lean) proves this relation transitive. Each column's
directed penalty is one if the new class is larger and
zero otherwise. Such a rise across two transformations
requires a rise across at least one constituent step.
The sum therefore satisfies a triangle inequality.
Length differences add because the number of commands
cannot increase.

The [local transfer](ZstdMergeTransfer.md) initializes
the relation for one pair and any valid shared suffix.
[UPriceStudy](../UPriceStudy.lean) checks three suffixes, nine run counts and five
match lengths. In 91 cases the final state reserve is
positive. For two length-34 copies followed by the
third suffix, the predicted cost falls from 58 to 47
bits, leaving exactly nine after the two-bit reserve.
Reproduce [UPrice](Data/UPrice.csv) with `lake exe UPriceStudy | cmp - Research/Data/UPrice.csv`. These are entropy inputs. Emitting a predicted offset
list would also require valid history transitions.
