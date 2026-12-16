# Constant segments of a delayed literal run

## Where can a delayed price change?

For a pending count n and prefix p the literal-length code uses
the first table entry whose upper limit u satisfies n+p ≤ u.
Passing this limit moves at u+1−n with subtraction saturated at
zero. A zero-width bit field can still change the state class
when its code changes. Merging equal bit widths is unsafe as a
general rule.

[PendingBands](../RCompress/Formats/Zstd/Joint/PendingBands.lean) takes the maximum shifted limit among all entries skipped
by that lookup, starting at zero. Its proof works for any list,
even with gaps, repeated limits or no hit. Every skipped entry
is skipped at the resulting lower endpoint. The first hit is
still a hit there and on every intervening prefix. The
`invariant` theorem transfers this to both components of the
pending resolution. A raw suffix needs only the origin. The
36-entry bound is specific to the chosen Zstandard codebook.

## Check the edge cases

[ZBandsStudy](../ZBandsStudy.lean) walks 131,074 positions for each of eight delays.
It locates the last passed upper limit by a separate prefix
scan of the sorted literal table, checks both lookup results
and validates the entire resulting segment against its first
resolution. With delay zero, 37 segments include the transition
beyond the upper bound. Only 32 boundaries actually change
the selected class or fee for the tested initial class.
The out-of-range checks exercise the total model. They grant
no permission to encode these counts in a block.

Reproduce [ZBands](Data/ZBands.csv) with `lake exe ZBandsStudy | cmp - Research/Data/ZBands.csv`. The definition computes one lower
endpoint in at most a table traversal. A future comparator can
precompute the 36 unshifted limits and enumerate relevant
shifts directly. There is no need to calculate a lower endpoint
for each p at run time.
