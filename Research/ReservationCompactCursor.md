# Advance past dead writes without loading their bytes

[JumpedCursor](../RCompress/Algorithms/Reservation/JumpedCursor.lean) first evaluates one normal cursor advance. For a nonzero capacity w, add the number of remaining discarded bytes and reduce modulo w. Handle zero separately. Starting with an ordinary advance preserves the interpreter's normalization of a malformed position. For valid initial positions one could use the sum of position and discarded length modulo w.

The formula has a constant number of natural-number operations. Division cost and integer width remain implementation concerns. Checked arithmetic or a reduced offset is needed in a bounded-word port. [OCSeekStudy](../Experiments/OCSeekStudy.lean) includes non-power-of-two capacities, repeated wraps and a synthetic initial cursor of 2^62 in [OCSeek](Data/OCSeek.csv). Reproduce with `lake exe CompactRingStudy OCSeek | cmp - Research/Data/OCSeek.csv`.
