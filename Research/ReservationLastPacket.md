# Eliminating the final history commit

[FinalOutput](../RCompress/Algorithms/Reservation/FinalOutput.lean) invokes the checked token process on the scheduled ring but returns only the private output after success. A failed packet yields no bytes. Equality with the full feeder follows from its [first-error result](ReservationPacketResult.md). Use this only at a genuine end of history. A resumable decoder must still expose the correct continuation state.

[NYLastStudy](../Experiments/NYLastStudy.lean) computes omitted replacement slots and logical write requests on successful packets with the [length forecast](ReservationForecast.md) in [NYLast](Data/NYLast.csv). The comparison holds the starting plan and output fixed. The current output must still be produced. Reproduce with `lake exe ScheduledRawStudy NYLast | cmp - Research/Data/NYLast.csv`.
