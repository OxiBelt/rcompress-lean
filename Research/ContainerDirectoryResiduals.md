# The exact peak of unmatched directory rows

The [one-sided comparison](ContainerDirectoryMerge.md)
can measure different resources using a nonnegative
weight on entries. Use weight one to count rows,
or the length of the copied header to account for
retained header bytes.

[DirectoryCredit](../RCompress/Formats/Container/DirectoryCredit.lean) charges a compared pair the smaller of the
two weights. On a valid match the weights agree.
Comparisons plus remaining observations are bounded
by the observed input weight, and comparisons plus
outstanding promises by the advertised weight.
The accounting becomes exact before mismatch.
A failure can abandon unneeded rows. Further chunks
cannot recover from a mismatched prefix. This
supports early refusal when both sides of a
comparison are already known.

## Placement

Suppose the first directory matches the earlier
and later entries in order. Let a and b be the
total weights on the two sides. The past queue
grows until the directory and the future queue
then decreases. `peak_at` proves that the peak
is max(a,b). It is at least ceil((a+b)/2), with
equality precisely when the sides differ by at
most one. Indivisible headers can prevent this.
The best attainable gap minimizes the heavier
side. This optimization need not minimize file
size, active body storage or their joint peak.

The queue price omits a fully buffered directory,
a list reversal's temporary storage, pointer data
and decoder output. Treat byte-pair charges as
a comparison allowance, especially on a mismatch
that an implementation could detect earlier.

## Checks

[OProofStudy](../OProofStudy.lean) tests 94 placements and 4,338 alterations,
with 3,948 failures detected before the last
listed step. At 32 equal headers, the first and
last positions each reach 32 pending rows and
128 header bytes. The central position reaches
16 rows and 64 bytes. Successful comparison work
is 32 rows and 128 header-byte pairs at all three.

Replay [OProof](Data/OProof.csv) with `lake exe OProofStudy | cmp - Research/Data/OProof.csv`.
