# Start an array fold at the first surviving byte

[CompactLoad](../RCompress/Algorithms/Reservation/CompactLoad.lean) uses the array's size and a nonzero fold start. The list extraction theorem appears only in the proof. The executable path performs one cursor calculation on an oversize packet, then visits the last w bytes. On short or exact packets it keeps the ordinary fold. The capacity-zero case touches no input cells.

For a concrete failure, start a fresh two-cell ring and offer 10, 11, 12. Full replay ends at cursor one. Folding only 11 and 12 from the original cursor ends at zero. [OCArrayStudy](../Experiments/OCArrayStudy.lean) checks exact state and a subsequent update in [OCArray](Data/OCArray.csv). The work counters are per row, with four starting positions tested. Reproduce with `lake exe CompactRingStudy OCArray | cmp - Research/Data/OCArray.csv`.
