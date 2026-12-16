# Advance a sparse ring without writing blanks

For a gap k smaller than capacity w, compute the live bitmap shifted
left by k modulo 2^w. If k ≥ w, set it to zero. The latter branch
also avoids constructing an arbitrarily large intermediate in Lean.
[BlankRanges](../RCompress/Algorithms/Waves/BlankRanges.lean) bounds the untruncated shift by 2^(2w) when needed and proves
equality to the clipped formula in both branches. It also proves
that a clear interval remains clear at each intermediate shift after
clipping.

[JBlankStudy](../JBlankStudy.lean) initializes each ring with a known repeating pattern, then
checks the full sparse state against repeated empty insertions and
two consecutive shorter skips. Reproduce [JBlank](Data/JBlank.csv) with `lake exe JBlankStudy | cmp - Research/Data/JBlank.csv`.
A zero-length bulk operation is counted as one call even though
the implementation can elide it for an already bounded bitmap.
Both algorithms avoid writing the row array on empty insertions.

Use explicit multiword shifts or zero tests at machine-width
boundaries. One mathematical shift need not take a single
instruction. Maintain the absolute time separately and advance it
by the full gap, including gaps longer than the ring.
