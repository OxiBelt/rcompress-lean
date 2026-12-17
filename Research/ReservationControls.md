# Window controls for online growth

[HorizonControls](../RCompress/Algorithms/Reservation/HorizonControls.lean) rejects zero denominators and uses the [least grid price](ReservationGrid.md) with the ceiling-clipped rule. The proof bounds the event count by B(log₂ v + 1) + 1 for B = ceil(d/(a−d)) with integer logarithms. The growth list uses newest-first order. A future decoder can reverse it once or compute the next target at each event.

[NMControlStudy](../Experiments/NMControlStudy.lean) verifies each event onset in [NMControl](Data/NMControl.csv). At 32,768 slots the 3/2 live and 5/2 peak policy takes 24 events and 114,632 materialized writes at uniform rate 9/2. The 2 and 3 policy takes 15 events and 98,272 writes at rate four. Ordinary powers of two starting at one require 16 events and 65,535 writes. Equal uniform guarantees leave room to optimize the realized total, event count or another workload-specific objective independently.

The largest controls only generate short lists of arbitrary-precision sizes. They allocate no full windows and do not establish the feasibility of native allocations or of fixed-width traffic counters. Reproduce with `lake exe ReservationCurveStudy NMControl | cmp - Research/Data/NMControl.csv`.
