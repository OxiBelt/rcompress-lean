# Minimum strict block under one leaf edit

Start from a compatible body with a missing 285 and a
[valid source book](DeflateDonor.md). Fix its parse and
distance codes. Add 285 by one permitted transfer or split,
sending exactly 286 literal/length widths and the original
number of distance widths.

## Algorithm and proof

[DonorTable](../RCompress/Algorithms/DonorTable.lean)
folds the ordinary symbols including the terminator into
an array of 286 counters. No header or body is needed to
decide whether a donor is available. Enumerate 285 indices
and two operations each. Test the depth bound and prevent
removing 256. On a transfer, require zero ordinary frequency.

[DonorSelect](../RCompress/Algorithms/DonorSelect.lean)
ranks each survivor i once. Add its [marginal body charge](DeflateDonorPrice.md)
to an arbitrary nonnegative fee. The minimum is stable in
increasing index order with transfer first. The additive
constant common to all plans disappears. Without any fee
the payload length is minimum over all eligible donors.
Only the selected body need be encoded.

[DonorBest](../RCompress/Formats/Deflate/DonorBest.lean)
adds the length of a header supplied by any verified
description writer. For the strongest guarantee use the
[exact header optimizer](JointHeader.md) with its equivalent
[zero-run acceleration](../RCompress/Formats/Deflate/ZeroHeader.lean).
Every complete-profile header and legal strict body using
any eligible one-leaf edit is at least as long as the
selected block. The ordinary block grammar holds at any
starting bit and for either final flag. Byte rounding is
monotone. A different parse, more edits or changing the
distance book can lead to a shorter block.

## Cost and limitations

[DonorSelection](../RCompress/Cost/DonorSelection.lean)
and [DonorExamples](../RCompress/Experiments/DonorExamples.lean)
prove exactly N+1 histogram events for N tokens and
1 through 569 charge rows. The maximum occurs with
227 widths of eight, 58 of nine and one length-258 token.
Every split and all but one transfer are possible.
The row count is not a bound on the complexity of an
individual header solve.

This list reference materializes symbols and rows and
accesses donor widths by index in a list. For a port,
accumulate directly into the 286 counters, use an indexed
width array, and reduce to a single best pair online.
With constant-time table access this takes O(N+570)
operations plus the chosen header searches, construction
and output. Our implementation regenerates the winning
header for final emission. Keeping it with the incumbent
trades memory for one fewer solve. The payload-only
winner is a cheap upper bound. Its excess block cost is
bounded by the difference in header lengths. That can
still change the number of bytes.

## Exhaustive serialization

`lake exe DSelectStudy --wide` compares both objectives
with every eligible serialized edit, once with the usual
three-tree menu and once with exact headers. The [18 cases](Data/DSelectWide.csv)
contain 1,134 eligible edits per policy. The payload winner
lost two of nine menu comparisons and four of nine exact
comparisons. On the 569-choice case, transferring literal
zero gave 248 bits with an exact header. Splitting literal
226 gave 242 bits, despite a larger payload.

On the 512-copy example with a one-byte history the best
separate dynamic block took 1,123 bits, or 141 bytes with
padding. The [earlier raw stream](DeflateStrictTransfer.md)
also included a fixed block carrying the seed. Account for
that seed before comparing full files. The reader checked
the selected output and a three-byte suffix in every case.

The default command omits the last two exact-header rows
to limit routine check cost. Reproduce the whole matrix
with the flag above. Counts and differences here are
per synthetic workload, with no native speed inference.
