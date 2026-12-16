# A synchronized scanner with early rejection

[OnlineMatching](../RCompress/Formats/Brotli/Scalars/OnlineMatching.lean) takes one group on each side, intersects its constraint with the accumulator and continues in all-groups mode. Reject is absorbing. With first-only semantics compare the two remaining byte strings once. Empty sides require both inputs to finish.

This version can stop on an incompatible first group without locating a potentially much later widest group. The executable list code assumes whole input words are available. Arbitrary packet cuts require a separate argument.

[LTOnlineStudy](../LTOnlineStudy.lean) records the checks in [LTOnline](Data/LTOnline.csv). Reproduce with `lake exe LTOnlineStudy | cmp - Research/Data/LTOnline.csv`.
