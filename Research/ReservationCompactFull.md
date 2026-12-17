# Prove erasure of old contents and occupancy

[FullReplacement](../RCompress/Algorithms/Reservation/FullReplacement.lean) temporarily views both arrays as vacant. Their next positions remain valid, and every later update addresses the same index as in the original run. The full-history lookup theorem gives array equality after replacement. Saturation gives equal occupancy. Arithmetic cursor motion gives the last field.

A complete overwrite still retains information about the old cursor. [OCWipeStudy](../Experiments/OCWipeStudy.lean) varies that cursor as a negative control in [OCWipe](Data/OCWipe.csv). Comparing only the retained byte order would miss a physical rotation and would require weaker downstream substitution rules. Reproduce with `lake exe CompactRingStudy OCWipe | cmp - Research/Data/OCWipe.csv`.
