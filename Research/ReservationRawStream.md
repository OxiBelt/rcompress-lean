# Strict stream and suffix interfaces

[GrowthRead](../RCompress/Algorithms/Reservation/GrowthRead.lean) gives separate entry points for a DEFLATE prefix with unread bytes and a whole-input inflation. Both preserve the reference interpretation of the last byte's padding. They also retain the original window and credit constraints. The output-only interface does not materialize the ring after the final token group.

[NYReadStudy](../Experiments/NYReadStudy.lean) uses a fixed-code body that begins with a distance-two copy and then needs distance three in [NYRead](Data/NYRead.csv). Every positive case leaves three sentinel bytes unread. Empty or too-short history, inadequate windows and insufficient credit are refused. The larger requested window does not enlarge the DEFLATE distance alphabet. Reproduce with `lake exe ScheduledRawStudy NYRead | cmp - Research/Data/NYRead.csv`.
