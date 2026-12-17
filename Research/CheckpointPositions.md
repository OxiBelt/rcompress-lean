# One copy of every live address

[LivePositions](../RCompress/Algorithms/Checkpoint/LivePositions.lean) numbers old bytes backwards, with zero the immediately prior byte. First keep 0 through k−1 where k is the clipped residual length. Then keep the touched positions at least k. The ranges cannot collide and the second list has unique source offsets. If k covers the initial extent, the entire second list vanishes.

[NFAddressStudy](../Experiments/NFAddressStudy.lean) independently enumerates every candidate address, compares membership and order, and accounts for both overlaps and untapped slots in [NFAddress](Data/NFAddress.csv). A position is charged once regardless of how many commands read it. Equal values in separate positions remain independent possibilities. Metadata for the shared parse and reach is assumed known. Reproduce with `lake exe CheckpointKeysStudy NFAddress | cmp - Research/Data/NFAddress.csv`.
