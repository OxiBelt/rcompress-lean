# Resource safety of all intermediate scans

[DistinctFailure](../RCompress/Algorithms/Reservation/DistinctFailure.lean) defines reachable states from the funded seed by the actual scan, successful index check and prospective resource test. The state theorem recovers a valid reference table and a funded installed pair at every such visit. A scan never goes backwards in its meter or exceeds the bit budget, even if the next append would be refused. An approved final traversal obeys the same caps.

[NQResourceStudy](../Experiments/NQResourceStudy.lean) checks each visit in [NQResource](Data/NQResource.csv), including 733 admitted reconstructions. The model charges logical storage of one price set. Native allocation granularity, temporary arrays during growth and working registers need a separate implementation budget. Reproduce with `lake exe GrowthAdmissionStudy NQResource | cmp - Research/Data/NQResource.csv`.
