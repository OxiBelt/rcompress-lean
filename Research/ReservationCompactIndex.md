# Recover every physical slot through backward lookups

[LoadedAddresses](../RCompress/Algorithms/Reservation/LoadedAddresses.lean) inverts the two branches of the circular address calculation. An index strictly below the cursor is reached by subtraction. For an index at or above the cursor, add capacity before subtracting. In particular the slot at the cursor denotes the oldest byte at full occupancy.

Full occupancy matters. Equal visible suffixes can leave different inactive bytes in a partially filled ring. [OCLocStudy](../Experiments/OCLocStudy.lean) starts two arrays with different contents, compares a complete overwrite and then shortens it by one. [OCLoc](Data/OCLoc.csv) records the resulting counterexamples to dropping the full-coverage premise. Reproduce with `lake exe CompactRingStudy OCLoc | cmp - Research/Data/OCLoc.csv`.
