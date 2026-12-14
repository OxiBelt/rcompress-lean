# Exact marginal cost of a donor

This uses the [complete source and one-leaf edits](DeflateDonor.md)
with a transcript accepted by the opt-in reader. Keep all
distances, match lengths and literals fixed. Compute the
ordinary literal/length histogram **including 256**.
Write f(i) for its counts and m for f(285). The latter
counts every length-258 token, even though the source has
no such leaf. Let w(i) be the old widths and a the width
allotted to 285. Both source and target end in symbol 256.

[DonorUse](../RCompress/Formats/Deflate/DonorUse.lean)
proves the following necessary and sufficient availability
test on any accepted body. Keep every split. Keep a
transfer only if f(i) = 0. Failing that test removes an
active code required by the unchanged parse. Header
legality alone cannot justify the edit.

## Pricing identity

Compute a common term C by pricing the ordinary event
list with the original widths. Treat 285 as zero width
and give it no length extra bits. Count all distance
prices and remaining extra bits. C is a number, which
need not represent a serializable body.

| Body | Bits |
|---|---|
| Source | C + m × (w(284) + 5) |
| Transfer i | C + m × w(i) |
| Split i | C + f(i) + m × (w(i) + 1) |

[DonorCharge](../RCompress/Cost/DonorCharge.lean)
derives the revised price from the lengths of actual
emitted bodies. [DonorHistory](../RCompress/Cost/DonorHistory.lean)
proves the source price for **every** compatible spelling.
Each actual use of 258 must have been via 284. For a split
of 284 itself, when w(284) < 15, this reduces to exactly
4m bits saved less f(284). Only remaining uses of 284
contribute to f(284), so lengths 227 through 257 enter on
the debit side of this test.

[DonorPiece](../RCompress/Formats/Deflate/DonorPiece.lean)
adds the new header length and three block bits and proves
ordinary block syntax for either final flag and any
starting bit. Carry the original LZ history and validate
the output independently. Never copy the old tree's
canonical bit patterns without checking the updated codes.
An implementation can tally the histogram while parsing
the transcript. The count-based definition here is an
exact specification for such a tally.

## Why even optimal local repair can grow

[DonorBody](../RCompress/Experiments/DonorBody.lean)
uses a complete comb. Literals 0 through 13 have widths
1 through 14. The end marker and 284 both have width 15.
Repeat the following group m times, for m positive.

1. Write the fourteen literals in order twenty times.
2. Copy length 257 at distance one.
3. Copy length 258 at distance one by the extra spelling.

All active symbols are needed. The two deepest leaves
cannot split. Every remaining choice charges 20m for
the old literal and at least 2m for the new leaf. The
source paid 20m for these length-258 spellings, apart
from the common term. Splitting literal zero attains
the lower bound. Hence even the best body grows by
exactly 2m bits. The formal family has an accepted
event transcript for every m. This result concerns the
one-leaf family with the same parse. Retraining or
changing the parse need a separate comparison.

## Reproduction

Run `lake exe DSwapStudy`. [All 34 workloads](Data/DSwap.csv)
include the break-even neighborhood and the loss family
through eight repetitions. The strict token parser with
an eleven-bit continuation agreed on all 5,546 edits.
Of 5,465 usable candidates 4,858 shortened the payload
and 62 lengthened it. Every newly observed minimum
also reproduced the bytes in the replay decoder using
a one-byte seed. Those counts describe synthetic cases.
Actual header costs can reverse any near tie.
