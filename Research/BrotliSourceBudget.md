# Joint window and Shared Brotli suffix admission

## Problem

Preserve resolved addresses when changing an old window A
to B and the LZ dictionary of length D to its **last K**
bytes. Require K ≤ D. Keep the static word lists, transforms
and context policy unchanged. At a resolved reference let P
count already produced output bytes, including the literals
of this command. Let d be its distance. Put M = min(A,P).
[RFC 9841 §3.2](https://www.rfc-editor.org/rfc/rfc9841#section-3.2)
specifies where the appended dictionary and word regions begin.

The independent predicate `Preserves` compares
[typed addresses](BrotliAddresses.md) at every site.
An LZ suffix reference is identified by distance from the
**end** of the external dictionary. Matching a position in
a suffix is meaningful because the suffix keeps the original
byte contents. Matching compressed output by coincidence
would define a larger search space.

## Exact reduction

1. If d ≤ M the new window must reach d. No constraint on K
   comes from this reference.
2. If M < d ≤ M+D, the retained suffix must cover d−M
   and min(B,P) must equal M. Require B ≥ M and pin B to
   A if P > A.
3. Otherwise the static word index is d−M−D−1. Require
   min(B,P)+K = M+D. Hence B ≥ M and the number of removed
   dictionary bytes must equal
   `min(max(0,B−A), max(0,P−A))`.

[SourceBudget](../RCompress/Formats/Brotli/SourceBudget.lean)
proves the three conditions equivalent to individual
address equality. The global lower bounds combine by
maximum, pins by disjunction. Static instructions contribute
the following smaller state from [WordSlack](../RCompress/Formats/Brotli/WordSlack.lean).
Use g = max(0,B−A) and c = D−K.

| Observed static slacks max(0,P−A) | Necessary and sufficient |
| --- | --- |
| None | No condition |
| One distinct value u | c = min(g,u) |
| Different values with minimum u | c = g and g ≤ u |

The static state alone is extensional over unrestricted
queries. Two unequal states have some distinguishing
growth and cut. Combining states implements intersection,
even when the slacks come from different blocks.

[BudgetFold](../RCompress/Formats/Brotli/BudgetFold.lean)
proves associativity, commutativity, repeated-trace invariance
and both directions of the trace criterion. The least
window is min(A,maximum site demand) even with suffix changes.
Keeping D always allows that window in the unrestricted
natural-number model. [BudgetLeast](../RCompress/Formats/Brotli/BudgetLeast.lean)
computes the shortest legal suffix at any fixed B, or
rejects precisely when no suffix works. With a static word,
any feasible K is unique. Without one, keep just the largest
explicit suffix offset.

## Compact representation

A cut cannot exceed D. A lone slack larger than D therefore
acts exactly like a mixed state with cap D, even if the stream
is vastly longer. Reducing a lone large slack to a lone D
would incorrectly permit all larger growth at cut D.

- [BudgetCompact](../RCompress/Cost/BudgetCompact.lean) proves
  that this normalization preserves all queries and the
  selected least suffix.
- [BudgetRecord](../RCompress/Algorithms/BudgetRecord.lean)
  proves equivalence of a compacting left fold to
  normalizing the full summary. There is one bounded-field
  update per site and one final constant-size query per
  proposed window. This assumes the caller has supplied the
  resolved position and distance.
- [BudgetFields](../RCompress/Algorithms/BudgetFields.lean)
  recovers all fields from a 188-bit word when both A and D
  are at most 2^62−16. From the low end place K's floor in
  62 bits, the window floor in 62 bits, the static tag in
  63 bits and the pin in one bit. Static encodings are zero
  for absent, 2u+1 for one and 2u+2 for varied. This is an
  upper bound on the summary payload, excluding A, D and the
  decoder. Four bits are spare in a three-word 64-bit layout.

## Evidence

Run `lake exe BSeedStudy` to compare the [49 rows](Data/BSeed.csv).
For A and D from zero through six take ordered pairs of sites
from all positions zero through eight and distances one through
twelve. For each trace and each B from zero through twelve
enumerate K from zero through D, comparing full original
and target addresses. Verify packing and reordered duplicates.

Of 7,429,968 queries over 571,536 traces, 2,871,722 admitted
some suffix. A shorter suffix worked in 915,551 queries.
In 399,966 of those there was a static word and a compensating
window increase. Additional length tests include positions
of 2^128 and both large-window maxima. The grid intentionally
contains tiny nonstandard windows and abstract sites with
no backing dictionary. It tests exact address geometry and
makes no claim of complete stream validity for these cases.
