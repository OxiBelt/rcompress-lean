# An explicit unreachable ceiling under simultaneous limits

[TightMemory](../RCompress/Algorithms/Reservation/TightMemory.lean) uses dS ≤ rv for v positive in the [index certificate](ReservationIndex.md), giving i ≤ 6dr. Hence the single ceiling 48rd·4^(6dr) defeats every possible plan under the stated deficit. At zero capacity the inequality follows from positivity. For r below 4d the earlier write-only obstruction suffices regardless of available memory. This argument even allows separate plans for every ceiling.

[NMImpossibleStudy](../Experiments/NMImpossibleStudy.lean) reports witness bit lengths in [NMImpossible](Data/NMImpossible.csv). A deliberately loose exponential bound keeps the proof elementary. Use the small arithmetic feasibility test in a planner. Searching up to the obstruction would be impractical. Reproduce with `lake exe ReservationCurveStudy NMImpossible | cmp - Research/Data/NMImpossible.csv`.
