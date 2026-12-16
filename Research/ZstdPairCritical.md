# Early literal availability versus issue rounds

[FourCosts](../RCompress/Formats/Zstd/Huffman/Pairs/FourCosts.lean) starts the arrival clock after the book, at the first byte of the entropy region. One stream becomes available after L(n) bytes. A four-stream reader may release its first lane after 6+L(ceil(n/4)). These quantities coincide at 16 and 17. For smaller permissible counts the jump table costs more than the early release saves.

For resident data, charge at most one byte per lane per round. An ideal four-lane single-stream decoder needs ceil(L(n)/4) rounds. Four physical lanes need L(ceil(n/4)) rounds for the longest stream, one more exactly at n modulo eight in {5,6,7}. This deliberately excludes jump parsing, issue setup, output order and checksum verification. It makes no claim about processor cycles. At a block size that requires four streams the single-stream price is a counterfactual.

[KLScheduleStudy](../KLScheduleStudy.lean) keeps both clocks in [KLSchedule](Data/KLSchedule.csv). Reproduce with `lake exe KLScheduleStudy | cmp - Research/Data/KLSchedule.csv`.
