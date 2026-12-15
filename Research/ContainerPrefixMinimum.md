# Exact memory for a zero-credit continuation problem

Give a deterministic reader a prefix from the
[equal-length address family](ContainerAddressFamily.md).
After suspension the reader sees only its saved state,
the fixed profile and family parameters, and a suffix.
Its answer is the Boolean success of extraction at zero
decoded-byte credit. The old input cannot be reread.
There is no offset list available from the application,
earlier output, external log or other side channel.

[DirectoryMinimum](../RCompress/Formats/Container/DirectoryMinimum.lean)
proves that k^n saved values are necessary and sufficient
for positive radix k and n regions satisfying
[the representability assumptions](ContainerDirectorySeparation.md).
All prefixes have the same total length and resource count.
Both can be free side information without weakening this result.

## Lower and upper bounds

If two digit lists shared a checkpoint, append the directory
and footer belonging to the second one. The receiver must
produce the same answer in both cases. The
[execution theorem](ContainerZeroCreditSeparation.md)
requires success exactly for the matching list. Therefore
the saved value must distinguish every list. A recursively
constructed product numbering has k^n indices. The counting
lemma gives the lower bound. For the converse use the index
to reconstruct a digit list and its original prefix, then
replay the independent reader. In particular for k = 2^r
the exact fixed width is rn bits. This is an information
bound. The constructive upper bound can require substantial
time and scratch during reconstruction.

## How large is the finite obstruction?

The format has 63-bit address fields. Arbitrary radix and
region counts cannot be used together. For k = 11, choose

    g = floor((2^63 − 6)/(14 × 64))
    n = 64g.

Both the address and directory constraints hold. Since
11^64 ≥ 2^221, any fixed-width Boolean continuation record
covering **all** inputs in this model needs at least
221g = 2,274,961,183,197,438,996 bits. The proof checks the
arithmetic by blocks. It never enumerates or allocates the
large domain. The number is a finite worst-case lower bound. A fixed application limit, random-access reread,
an external transcript or permitting error changes the problem.

[LCountStudy](../LCountStudy.lean) checks 11,026 ranks in
63 grids, exhaustively in small grids and at evenly spaced
points otherwise. At radix eleven and 64 resources, the
901-byte prefix requires 222 bits. Unused encodings outside
the exact population should be rejected by an external codec.
Replay [the results](Data/LCount.csv) with
`lake exe LCountStudy | cmp - Research/Data/LCount.csv`.
