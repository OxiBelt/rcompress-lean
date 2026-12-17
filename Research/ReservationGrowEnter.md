# Create a schedule from the parsed window

[GrowingCursor](../RCompress/Algorithms/Reservation/GrowingCursor.lean) chooses a schedule only on transition from the window field. Before that, the decoder has no window and no reservations. After that, preserve the controller during parsing. Only delivery can advance it or retire it. The decoder's requested window stays unchanged even if the scheduler uses a much smaller ceiling.

[OAStateStudy](../Experiments/OAStateStudy.lean) enumerates all 15 ordinary and 53 extended width encodings with seven budgets and three strategies in [OAState](Data/OAState.csv). Reading a window can construct queue metadata. Its length is bounded by the base-two logarithm of the capped ceiling rounded down, plus two. The zero-cell result concerns only the history array. Reproduce with `lake exe GrowingBankStudy OAState | cmp - Research/Data/OAState.csv`.
