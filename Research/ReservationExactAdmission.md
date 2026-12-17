# The same admission as measuring a complete execution

[LimitEquivalence](../RCompress/Algorithms/Reservation/LimitEquivalence.lean) uses the [prefix lower bound](ReservationEarly.md) to discard paths at their first unavoidable violation. If no such violation occurs the checked execution issues the same requests as the unrestricted loop. At the end the [forecast](ReservationAllowance.md) equals the reverse walk's observed work. The conclusion gives the same complete state or the same obstruction record, including all counters.

[NQRunStudy](../Experiments/NQRunStudy.lean) checks 1,560 admissions and 4,200 refusals in [NQRun](Data/NQRun.csv) using zero limits and unit perturbations of both coordinates. This is exact admission for a specific packed procedure. A different representation may still solve the same problem more cheaply. Reproduce with `lake exe GrowthAdmissionStudy NQRun | cmp - Research/Data/NQRun.csv`.
