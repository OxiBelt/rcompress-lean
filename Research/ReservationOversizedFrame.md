# Refuse impossible output before dictionary lookup

[FrameRestriction](../RCompress/Algorithms/Reservation/FrameRestriction.lean) derives a contrapositive from the bounded frame specification. If a present declaration exceeds remaining credit, no dictionary can enable success. An absent field passes this necessary test even with zero credit.

Test this predicate before acquiring a potentially large dictionary. The option API identifies every refusal with the same value. A diagnostic API promising a particular order of failures would need a separate argument. Passing the test never licenses output by itself.

[NZOmitStudy](../Experiments/NZOmitStudy.lean) spans present and unavailable IDs across varying credits and declarations in [NZOmit](Data/NZOmit.csv). Counts measure eligible early refusals. The experiment assigns no lookup time to them. Reproduce with `lake exe ScheduledFrameStudy NZOmit | cmp - Research/Data/NZOmit.csv`.
