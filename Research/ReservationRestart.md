# A matched full-rescan baseline

[RestartProbes](../RCompress/Algorithms/Reservation/RestartProbes.lean) compares two searches on the same table. If their first successful indices differed, the earlier one would be in a certified skipped interval of the later one. The same argument covers exhaustion. The probe equations then give the exact difference. A restart pays j+1 on a hit at j and the table size on failure. This validates the analytical restart counts in the [cursor study](ReservationCursor.md).

[NNResetStudy](../Experiments/NNResetStudy.lean) actually runs both scans through target 2,048 in [NNReset](Data/NNReset.csv). Summing the incoming cursors gives the observed difference of 5,757,264 probes. Both baselines reuse all previously computed optimum prices. This isolates the effect of where the scan begins, independently of physical memory behavior. Reproduce with `lake exe GrowthRecoveryStudy NNReset | cmp - Research/Data/NNReset.csv`.
