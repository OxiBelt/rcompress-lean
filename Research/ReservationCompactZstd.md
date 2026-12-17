# Prove the one-write Zstandard limit

[CompactBlock](../RCompress/Algorithms/Reservation/CompactBlock.lean) uses both the block output bound and remaining credit. Total credit cannot be less than this block's successful output. The other ceiling is at least the window minus one. A legal block can produce at most the smaller of window and 131,072 bytes. Only a strict one-byte difference can remain, and a dictionary or inclusive policy closes that difference.

This result is specific to one transfer per nonterminal block. It cannot be extrapolated to arbitrary grouping of decoded blocks. [OCZstdStudy](../Experiments/OCZstdStudy.lean) tests full and one-short synthetic block outputs through both reach rules, with and without a dictionary in [OCZstd](Data/OCZstd.csv). The grid includes tiny synthetic contexts. The ordinary 1,024- and 32,768-byte cases also realize the one-write boundary. Reproduce with `lake exe CompactCodecStudy OCZstd | cmp - Research/Data/OCZstd.csv`.
