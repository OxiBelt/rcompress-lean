# Count and rank the three-tile histories

Let A(n) be the number of [words](ContainerTileFamily.md)
occupying exactly n bytes after the common initial resource.
There is a unique all-padding word at lengths zero through
three. A longer word starts with a one-byte pad, a four-byte
visible resource or a four-byte hidden resource. The choices
are disjoint. Therefore

    A(0) = A(1) = A(2) = A(3) = 1
    A(n+4) = A(n+3) + 2 A(n).

[TileCounting](../RCompress/Formats/Container/TileCounting.lean)
proves equality between the recurrence and the length of
the independent exhaustive list. `roll` maintains a four-count
window, dropping the oldest entry and producing the next
one by the recurrence. There are n iterations for the
window starting at A(n). The values can grow beyond a
machine word.

## Inversion

Rank the three possible heads in the order given above.
In a word of length n+4, head intervals start at zero,
A(n+3) and A(n+3)+A(n). Add the suffix's rank to its
interval start. Decoding chooses the interval, removes
the starting index and reduces the byte count by one
or four. The two inverse proofs show all histories have
different indices and all indices below A(n) describe
one history. Combining these facts with the count
precludes duplicates in the independent enumeration.

The direct definitions can reevaluate counts and suffix
lengths during recursion. Treat them as an oracle for a
later streaming ranker. Check ranges before using the
total unrank operation on an external code. Its modulo
fallback outside the domain should not silently change
a corrupt checkpoint.

[TCountStudy](../TCountStudy.lean) checks every index
through 20 tile bytes and 33 samples at each of five
larger lengths. All 8,320 comparisons matched. At length
64 the count is 568,430,652,855. At length 256 the index
requires 160 bits. Replay [the table](Data/TCount.csv)
with `lake exe TCountStudy | cmp - Research/Data/TCount.csv`.
