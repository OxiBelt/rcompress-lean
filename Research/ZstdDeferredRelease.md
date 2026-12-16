# Characterize exactly which offset entries survive

## Exact predicate for carrying an entry

Use the [copy update](ZstdDeferredCopy.md) on a valid
record. If the new distance equals its target, the
rank is already known. Otherwise two different known
prior distances plus an unseen third settle the entire
history. No other case releases the entry.

[DeferredRelease](../RCompress/Formats/Zstd/Reverse/DeferredRelease.lean) also proves that a survivor retains its original
target and literal and terminal flags. It remains valid.
For any distance z, membership in its new prior set is
equivalent to z being the new distance or a member
before the update. This is the key invariant for
comparing two records in the same list.

## Evidence

[UReleaseStudy](../UReleaseStudy.lean) enumerates every ordered history shape and
legal target over alphabets of size one through twelve.
It fixes both flags because the survival criterion is
independent of them. Of 49,842 updates, 14,014 keep
the entry. With twelve distances, 4,224 of 17,568 keep
it. Reproduce [URelease](Data/URelease.csv) with `lake exe UReleaseStudy | cmp - Research/Data/URelease.csv`. These inputs enumerate
structural states, without weighting them by how often
a parser reaches them.
