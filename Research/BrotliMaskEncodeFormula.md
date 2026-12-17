# A closed encoder bound and a common extremal word

[RankCost](../RCompress/Formats/Brotli/Snapshots/RankCost.lean) checks the first nine encoder maxima in the kernel, then uses the add-five period every three bytes to prove the formula for arbitrary length. Each valid direct inverse path costs one more weight per position than the corresponding rank computation. Its worst cost is therefore the rank maximum plus n. At 31 bytes this gives 82 weight reads before deferral and 60 after deferral.

For the joint witness repeat the three octets 248,192,65 nine times, then append 248,224,65,65. This is a synthetic byte vector. It need not be valid text or occur in the standard dictionary. The proof checks its entire path charge and shows that its legal rank replays with the decoder maximum.

[MJCostStudy](../Experiments/MJCostStudy.lean) gives all closed values and tests the two separately constructed extremal words in [MJCost](Data/MJCost.csv). The last column counts joint hits among those two attempts for lengths up to 31 only. The two attempts can even select the same witness. Reproduce with `lake exe MaskCostStudy MJCost | cmp - Research/Data/MJCost.csv`.
