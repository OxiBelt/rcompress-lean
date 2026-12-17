# Vary credit without moving successful packet boundaries

[PrefixAllowance](../RCompress/Algorithms/Reservation/PrefixAllowance.lean) uses the resumption theorem for repricing a delivered prefix. Every demanded size on the accepted path fits the eventual output. A paused step that could become admissible only at a larger credit would have to agree with the first step of a successful continuation. That step already fits, ruling out such a change. Induction propagates the prefix result through the packet list.

Do not project arbitrary failed logs across different budgets. [OBRaiseStudy](../Experiments/OBRaiseStudy.lean) adds a trailing byte and reduces credit by one in [OBRaise](Data/OBRaise.csv). Both attempts fail yet the earlier pause can differ. Fixed-budget substitution across policies remains valid even in this case. Reproduce with `lake exe GrowthMeterStudy OBRaise | cmp - Research/Data/OBRaise.csv`.
