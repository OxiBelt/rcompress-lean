# Growth policies for actual reader adapters

[HistoryStrategies](../RCompress/Algorithms/Reservation/HistoryStrategies.lean) keeps the [minimum terminal policy](ReservationPrice.md), the [minimum regret policy](ReservationRoundedBill.md) and [ordinary powers](ReservationDoubling.md) distinct. The first two optimize separate objectives for the same growth budget. No choice affects the accepted byte language. The queue representation is used here for the three-way comparison.

[NYPolicyStudy](../Experiments/NYPolicyStudy.lean) checks ordering, local acceptance, invoice and logarithmic schedule size in [NYPolicy](Data/NYPolicy.csv). The work charge covers replacement arrays. A port can compute events lazily using the indexed policy formulas where available. Reproduce with `lake exe ScheduledRawStudy NYPolicy | cmp - Research/Data/NYPolicy.csv`.
