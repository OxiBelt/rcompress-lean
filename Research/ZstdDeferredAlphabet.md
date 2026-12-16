# Embed compact witnesses in legal byte histories

## From patterns to real expansions

Use the [nine-token construction](ZstdDeferredWitness.md).
Its literals are zero and every copy is three bytes
with a target from the pattern. [DeferredAlphabet](../RCompress/Formats/Zstd/Reverse/DeferredAlphabet.lean) proves the
absence of adjacent equal-distance copies and an
output bound of nineteen. With D leading zeroes,
each requested distance in one through D has an
available source. Copying preserves the zero history.

One theorem admits D through the 131,071-distance
limit with the history supplied. A second makes that
history explicit as D literals within the same block,
assuming D + 19 fits. This suffices through D = 131,053.
The result does not require a single input or search
row to reach all patterns simultaneously.

[UReadyStudy](../UReadyStudy.lean) runs both kinds of replay across every pattern
over alphabets through six. The largest such case has
4,105 states and a longest complete output of 25 bytes.
Reproduce [UReady](Data/UReady.csv) with `lake exe UReadyStudy | cmp - Research/Data/UReady.csv`. The full width proof
will distinguish representable patterns, legal suffixes
and the subset used by a particular input.
