# Only first occurrences are needed

## Can a repeated column ever help?

Process the plane list while tracking the fields still
needed. A first occurrence removes its plane from this
set. Later occurrences must pass for every surviving
candidate. They cannot remove an index, so no other
stage changes its input list.

[KeyNormalize](../RCompress/Formats/Zstd/Joint/KeyNormalize.lean) proves that the cleaned list belongs to the
[finite menu](ZstdKeyOrders.md) whenever the original
covers all five positions. Its trace is a subsequence of
the original. Summing any natural-valued function of
each stage's active length cannot increase. The tariff
itself need not be monotone. The guarantee covers per-byte
reads, packed batch counts and active-stage overhead.
Stateful charges depending on previous plane choices are
outside this theorem.

## Check full lists with redundant reads

[ZKeyOnceStudy](../ZKeyOnceStudy.lean) uses the entire permutation menu and six queries,
with zero, one, two and eight extra copies of each stage.
The final case changes from 418,440 to 74,760 candidate
reads and from 72,840 to 11,400 ideally packed eight-lane
batches. All final match lists are identical. Reproduce
[ZKeyOnce](Data/ZKeyOnce.csv) with `lake exe ZKeyOnceStudy | cmp - Research/Data/ZKeyOnce.csv`.
