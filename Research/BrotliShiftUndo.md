# A shortest undo schedule with at most two operations

[ShortestUndo](../RCompress/Formats/Brotli/Scalars/ShortestUndo.lean) returns the empty list when the displacement vanishes modulo the word period. It returns [32767, 1] for the sole exceptional combination and the modular negation otherwise. The lower bound rules out length zero by the period and length one by the signed-range theorem.

This cost is the number of internal operations with a fixed mode. No claim is made that a single dictionary entry can transmit a sequence of operations. The theorem can guide preprocessing and reversibility checks for transformed candidates.

[LSTwoStudy](../LSTwoStudy.lean) records the checks in [LSTwo](Data/LSTwo.csv). Reproduce with `lake exe LSTwoStudy | cmp - Research/Data/LSTwo.csv`.
