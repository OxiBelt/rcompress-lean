# One committed prefix followed by exact continuation

[RobustFrame](../RCompress/Formats/Zstd/Templates/Schedule/Robust/RobustFrame.lean) renders the committed blocks with a last indicator supplied by the continuation's emptiness. It then solves the remaining chunks exactly from the actual exit table and renders that suffix. The route concatenation lemma proves legality and gives the sum of the two body charges.

Both frames have the same six-byte profile header. This preserves the regret bound when comparing actual lengths. The prefix itself does not inspect unseen data. A writer at a physical boundary must still know whether to set the terminal bit.

[KRFrameStudy](../KRFrameStudy.lean) compares both serialized lengths, actual loss and the returned upper bound in [KRFrame](Data/KRFrame.csv). Reproduce with `lake exe KRFrameStudy | cmp - Research/Data/KRFrame.csv`.
