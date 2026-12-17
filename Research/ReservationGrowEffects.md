# Preserve recent distances and transformed words

[GrowingCommit](../RCompress/Algorithms/Reservation/GrowingCommit.lean) reuses the checked effect interface. An ordinary or shared copy updates the recent-distance queue according to its tag. A static word appends the resolved byte string and preserves that queue. The proof derives the access condition from successful preparation, so callers need no separate assumption about physical capacity.

Keep addressing and output size in different fields. A transformed word can contribute a different byte count from the length used to select it. [OACommitStudy](../Experiments/OACommitStudy.lean) checks reconstructed bytes and recent-distance state after successful operations and compares failure too in [OACommit](Data/OACommit.csv). No search or dictionary compression ratio claim follows. Reproduce with `lake exe GrowingBankStudy OACommit | cmp - Research/Data/OACommit.csv`.
