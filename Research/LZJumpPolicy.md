# Cut off obvious cases before searching the ladder

[JumpPolicy](../RCompress/Algorithms/Waves/JumpPolicy.lean) packages a selection function and a proof that its output
fits the remaining input and satisfies the
[clear-prefix condition](LZCoverMasks.md). It supplies scalar,
single-position, dyadic and exact binary choices. A wrapper first
checks whether the current intersection already forces a zero
jump. With no support or live bits it returns the entire cap.
Otherwise it delegates to the selected policy.

The binary option is exact whenever the cap is strictly below
two raised to the level count. The zero-mask shortcut can exceed
that range because all future intersections are empty. Longer
nontrivial inputs need either another decision or a stronger
argument about the masks.

[JHybridStudy](../JHybridStudy.lean) compares each wrapped policy to its base and an independent
scan over fifteen positions. For seven-bit masks the exact choice
advances by 10,822 positions in total and the dyadic one by 8,479.
Reproduce [JHybrid](Data/JHybrid.csv) with `lake exe JHybridStudy | cmp - Research/Data/JHybrid.csv`. These queries are synthetic and equally
weighted. The test frequencies need not represent any particular
corpus. The wrapper adds its own branches and mask operations.
