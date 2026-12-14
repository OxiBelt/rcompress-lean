# Retaining the unused part of a charge sample

The [charge-only guard](ContainerHintGuard.md) can overshoot
the current entry. If every entry is five bytes long,
independent 38-byte samples repeatedly visit the same
sites. Keep the surplus for the next entry.

[DirectoryCache](../RCompress/Algorithms/DirectoryCache.lean)
formalizes the invariant. The held bytes are a prefix
of the remaining directory and their count is at most
38. Fetch enough new bytes immediately after that
prefix to fill to 38, clipped to the remaining length.
After interpreting the charge and stride, drop exactly
the stride from the sample. For a long item, the retained
prefix becomes empty. The new sample equals the one
used by the earlier independent probe.

[DirectorySample](../RCompress/Cost/DirectorySample.lean)
executes this with a read counter and a bounded number of
iterations. Its starting fuel is ⌈B/5⌉ for a B-byte
entry region. It returns the same guard answer and
unused credit on every input. Even on a failed check,
the total number of newly requested bytes is at most B.
The induction reserves credit for bytes already in the
cache when comparing remaining budgets.

## Exact successful cost

For actual entry widths nᵢ the number of newly requested
bytes on a successful scan of an interpreted list is

```text
sum over i of min(38,nᵢ)
```

[DirectoryRetention](../RCompress/Cost/DirectoryRetention.lean)
defines this quantity over original entry spellings and
proves the identity. When the next entry is close, charge
only the distance to it. Its own request already accounts
for the overlap. When it is distant, charge all 38 bytes.
The last entry never pays beyond the end.
[DirectoryStream](../RCompress/Algorithms/DirectoryStream.lean)
integrates the scan and proves equality of final extraction
on arbitrary archives and limits.

## Comparison

`lake exe CCarryStudy` uses an independent array of
touched positions to compute the union of samples up to
the actual stopping position. The [bills](Data/CCarry.csv)
agree on all twelve stream and limit settings. For the
1,280-byte tiny directory, overlapping inquiries would
request 9,602 bytes, dropping to 1,280 with retention.
For 64 maximal entries neither policy repeats data. Both
request 2,432 of the 39,488 bytes at sufficient credit.
For the mixed layout at credit zero, stopping at entry
three takes 63 bytes with retention and 114 without.

`lake exe CCarryStudy --oracle` compares guard decisions
and complete extraction under both suffix modes on
[7,170 checks](Data/CCarry.txt). Inputs include bad
copies, the short-footer counterexample, truncations,
and high-bit mutations. The guard does not replace
validation. The 38-byte retention bound excludes the
source array, decoding state, caller credit, addressing
fields and implementation temporaries. A native variant
can keep a small rolling buffer. Worthwhile reuse also
depends on request, copy and shift costs. No native
throughput claim is made.
