# Record output and allocation charges in one pass

[GrowthReport](../RCompress/Algorithms/Reservation/GrowthReport.lean) carries a consumer output array, the current cursor and a reversed list of events and charges. Each step reads one packet, captures the event, delivers pending bytes and records the observed before-and-after charge. One final reversal restores chronological order. The proof separates these two projections by induction.

The meter intentionally retains the entire output for comparison with source data and one report per packet. Account for this instrumentation separately from a streaming consumer. [OBSessionStudy](../Experiments/OBSessionStudy.lean) includes a shared transformed word and ordinary malformed inputs in [OBSession](Data/OBSession.csv). Reproduce with `lake exe GrowthMeterStudy OBSession | cmp - Research/Data/OBSession.csv`.
