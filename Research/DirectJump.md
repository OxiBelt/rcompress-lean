# One transfer for a constant-distance run

## Formula

Given current occupancy o and a positive capacity k, only
f = max(k−o,0) more bytes can enter the already charged wave.
For a run of length n ≤ f, add n to occupancy. Otherwise set
j = n−f−1, charge ⌊j/k⌋+1 issues and retain occupancy 1+(j mod k).
This zero-based final index treats exact multiples correctly,
leaving a full issue rather than a zero occupancy.

[DirectJump](../RCompress/Algorithms/Waves/DirectJump.lean) proves the recurrence under a final byte using quotient
and remainder arithmetic. The base and successor laws then
identify `jump` with the [byte scan](DirectCarry.md) and
establish composition for every split. This works even if the
incoming occupancy exceeds the next operand's capacity.

## Consequences

At width w a constant distance d has k = min(w,d). Feed the
jump to the [run generator](WaveRunGeneration.md) and it gives
the exact carry for the complete periodic operand program.
The reference is a lane fold with the same incoming state.
One quotient and remainder pair is charged for each nonfree
run. Free runs require only comparisons and additions.
Arithmetic range and the cost of division remain platform
questions. Frequent short runs may favour byte-level scanning.

[DJumpStudy](../DJumpStudy.lean) checks 75,312 transfers across all incoming occupancy
values at eleven widths, including splits, exact multiples
and capacity one. 13,476 cost no further issue. On the
separate periodic controls 25,933 callbacks give the same
states as 561,504 operand visits. Reproduce [DJump](Data/DJump.csv) with `lake exe DJumpStudy | cmp - Research/Data/DJump.csv`.
The test includes a ceiling below d to compare the two total
functions, without treating that ceiling as feasible storage.
