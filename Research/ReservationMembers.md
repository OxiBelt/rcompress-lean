# Concatenated gzip members and shared credit

[GrowthGzip](../RCompress/Algorithms/Reservation/GrowthGzip.lean) transfers [the member parser](ReservationGzipMember.md) recursively. The remaining output credit falls by the member length. History and optional field state are fresh for each member. The original lower bound on member size supplies fuel even for multiple empty payloads.

[NYManyStudy](../Experiments/NYManyStudy.lean) uses all-optional headers and varying token group widths in [NYMany](Data/NYMany.csv), with 75 additional trailing-byte refusals. The one-member case carries an empty payload. A complete gzip file must still contain at least one member. Reproduce with `lake exe ScheduledWrapStudy NYMany | cmp - Research/Data/NYMany.csv`.
