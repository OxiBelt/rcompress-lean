# Reverse repair from an overfull prefix book

The [adverse family](PrefixBidSharp.md) suggests
examining one additional book. Let the slot price
where capacity first fits be p > 0. The depths from
p−1 use 2^b+h slots with h positive and are also
individually optimal at p. Keep this assignment as
a reference. Consider lengthening exactly one active
leaf enough to recover h slots.

## Selection

[SingleLength](../RCompress/Spec/SingleLength.lean)
defines an independent single-position edit relation
and proves its weighted price and contribution to
the released capacity. Suppose the old depth d owns
m = 2^(b−d) slots.

1. Reject the leaf if m ≤ h. Even the deepest active
   leaf still takes a slot.
2. Take e = b−floor(log2(m−h)) otherwise. Its new
   mass is the largest power of two that fits.
3. Rank this offer by f(e−d), where f is frequency.
   Retain the least increase, with first occurrence
   breaking ties. If there are no offers, report
   failure and keep the earlier feasible method.

[PayDeficit](../RCompress/Prefix/PayDeficit.lean)
proves the formula. [DepthCorrection](../RCompress/Algorithms/DepthCorrection.lean)
considers one offer per position, while its comparison
theorem covers all longer depths. [CorrectionPrice](../RCompress/Cost/CorrectionPrice.lean)
checks Kraft feasibility, bounded depths and subsequent
capacity filling. The chosen price is optimal among
one-leaf repairs **before** the final fill. The fill
may shorten a different leaf. No minimum after further
edits is assumed.

[CorrectionBound](../RCompress/Cost/CorrectionBound.lean)
uses the overfull reference as a lower certificate.
If a feasible change costs no more than ceil(ph/2^b)
extra bits, its result attains the integer optimum.
The same test applies to a completed result after
including any recovered bits.

## Work and exceptions

The scan uses at most one integer logarithm per
leaf and one minimum reduction. Candidate storage
can be one index, new depth and price. The reference
uses list recursion. Construction applies the
winner and the [single fill pass](PrefixCapacityPass.md).
A port could run the forward and repair calculations
on the shared threshold results and choose the cheaper
book. This adds work even when no offer is possible.

`lake exe PReverseStudy` compares with every longer
depth on [65,792 profiles](Data/PReverse.csv). The
438,016 position checks corresponded to 195,090
individually feasible edits in the exhaustive search.
Only 33,314 profiles admitted any one-leaf repair.
Of those, 26,578 became optimal and 26,027 reached
the price certificate. The largest observed residual
loss was two bits. No post-fill comparison missed
the minimum on this grid. This is a finite observation.
