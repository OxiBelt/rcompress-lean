# Account for every growth transition

[MeterControl](../RCompress/Algorithms/Reservation/MeterControl.lean) charges a destination array at its full size each time the old one is replaced. A changed step also accounts for coexistence of old and new arrays. A no-growth request preserves the entire control state. The invoice excludes the normal write of a newly decoded byte and excludes the scheduler queue and the caller's output buffer.

[NWTraceStudy](../Experiments/NWTraceStudy.lean) compares three strategies at nine ceilings in [NWTrace](Data/NWTrace.csv). At 32,768 slots, the terminal policy, rounded policy and powers charge 65,520, 98,272 and 65,535 materialized writes. All obey the same 2, 3, 4 factor limits. The work-rate column reports sixteenths with upward rounding. Reproduce with `lake exe ReservedRingStudy NWTrace | cmp - Research/Data/NWTrace.csv`.
