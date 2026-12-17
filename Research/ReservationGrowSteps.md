# Match every Brotli parser step and progress gate

[BeginGrowth](../RCompress/Algorithms/Reservation/BeginGrowth.lean) treats the window, raw and metadata alignment, coding descriptions, coded commands and terminal states separately. A step can consume bits without emitting output. A zero-input transition can still reduce the syntax rank. The next proof needs both facts to accept legitimate progress without permitting a cycle.

[OAHeadStudy](../Experiments/OAHeadStudy.lean) checks every byte prefix of five short fixtures in [OAHead](Data/OAHead.csv). The malformed fixture reaches terminal syntax on four prefixes. Final validity still depends on fill and the absence of trailing bytes. Reproduce with `lake exe GrowingBankStudy OAHead | cmp - Research/Data/OAHead.csv`.
