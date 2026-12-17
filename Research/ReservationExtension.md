# Affordable capacities form an interval

[ExtensionLimit](../RCompress/Algorithms/Reservation/ExtensionLimit.lean) takes limits at demand x+1. A saturated negative allowance becomes zero, which cannot pass the strictly larger capacity condition. This prevents a wrapped subtraction from accidentally enabling a destination. Lower cumulative work with the same old capacity can never remove a future choice.

[NLReachStudy](../Experiments/NLReachStudy.lean) includes deliberately impossible starting invoices as well as reachable ones. [NLReach](Data/NLReach.csv) enumerates the complete potential next range, including values just above the live cap. Some eligible intervals contain hundreds of integers, so expanding every outgoing edge would waste work. Reproduce with `lake exe ReservationLimitsStudy NLReach | cmp - Research/Data/NLReach.csv`.
