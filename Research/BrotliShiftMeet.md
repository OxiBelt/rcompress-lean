# Intersect two candidate sets by checking one field

[CandidateMeet](../RCompress/Formats/Brotli/Scalars/CandidateMeet.lean) orders the two rows by step. If the row of smaller step permits the first value of the other, keep the latter. Otherwise reject. All members of the finer congruence have the same low bits needed by the coarser one. An already rejected row cannot be revived.

This reduction works because the fixed field widths are nested. An arbitrary collection of unrelated moduli would need a different intersection algorithm. The result supports streaming and tree reductions without a parameter-sized scratch array.

[LTMeetStudy](../LTMeetStudy.lean) records the checks in [LTMeet](Data/LTMeet.csv). Reproduce with `lake exe LTMeetStudy | cmp - Research/Data/LTMeet.csv`.
