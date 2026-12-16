# Test a whole interval of suffix ages

Let P be the size mask and M the current live suffixes. Assume the
next j inserted rows are empty. Their effect on M is a shift by j
toward higher ages. Test P against that shifted value. To prove a
whole run empty, precompute

```
cover(P,k) = OR over j in [0,k) of (P >> j)
```

[CoverMasks](../RCompress/Algorithms/Waves/CoverMasks.lean) checks that bit i in this mask means some P bit i+j is set.
The intersection with M vanishes exactly when every one of the k
shifted tests vanishes. A parser must separately justify that a
failed test produces an empty row. Induction then discharges the
assumption about intervening insertions.

[JShiftStudy](../JShiftStudy.lean) enumerates all masks at widths three, five and seven for
seven interval lengths. At width seven and length seven the current
row alone would allow 2,187 skips. Only 576 whole intervals are
clear. Reproduce [JShift](Data/JShift.csv) with `lake exe JShiftStudy | cmp - Research/Data/JShift.csv`. The direct cover takes k shifts
including a trivial shift by zero. A reusable table can amortize
this across many input positions.
