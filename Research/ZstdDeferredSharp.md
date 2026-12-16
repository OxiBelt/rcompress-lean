# Prove the exact pending-entry work maximum

## Sharp work bound

Each token can introduce at most one pending entry.
After k steps there are at most min(k,3) entries. Sum
the visits to each suffix, including the final evaluation.
[DeferredSharp](../RCompress/Formats/Zstd/Reverse/DeferredSharp.lean) gives the exact upper bound

    n + max(n−1,0) + max(n−2,0).

For n at least three put three distinct copy distances
at the right end and literals before them. Shorter
words have direct witnesses. This establishes sharpness
for the syntactic work model, without requiring short
witnesses to be reachable from empty byte history.

## A legal example using the full ledger

Take the proved 22-byte expansion with targets 5, 10
and 15. Start from (1,2,3). Its three deferred fees
are 8, 8 and 4. Replacing the first starting slot by
5, 10 or 15 changes just the first, second or third fee
respectively. An implementation cannot simply discard
any one of these charges. This observation leaves open
other ways to encode their combined effect.

[ULimitsStudy](../ULimitsStudy.lean) enumerates a literal and three copy tokens
through length eight. Among the 65,536 longest words
the exact maximum of 21 occurs 6,144 times. Reproduce
[ULimits](Data/ULimits.csv) with `lake exe ULimitsStudy | cmp - Research/Data/ULimits.csv`. The count measures entry visits
without pricing the surrounding parser or memory layout.
