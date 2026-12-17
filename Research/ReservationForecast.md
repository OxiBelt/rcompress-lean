# A payload-independent price forecast

[ForecastRelease](../RCompress/Algorithms/Reservation/ForecastRelease.lean) advances the controller to min(window,used+length) without reading any payload. After a packet the new occupancy equals the smaller of final held capacity and the previous used count plus packet length. That identity supplies the next input to the recursion. Hence two sequences of arrays with equal lengths at every position must have identical ring charges.

[NXForecastStudy](../Experiments/NXForecastStudy.lean) compares the forecast against three different byte values through 32,768 slots in [NXForecast](Data/NXForecast.csv). Rows marked with zero actual checks are arithmetic only. This method can price multiple packetizations without copying payload bytes again. A planning pass must itself be charged if the lengths are not already available.

The [overlap study](ReservationActualBatch.md) was also cross-checked with direct accounting and this forecast, before and after the [ring bookkeeping reorder](RollingHistory.md#array-ownership-during-a-point-update). All four 200-row outputs had SHA-256 `872d1f38b22d1e649ab14f667d14e7cf9132a52e8692fad4ee051dad38d9d70e`. That session cross-check is separate from the universal price and semantic proofs. Reproduce with `lake exe GrowthTransferStudy NXForecast | cmp - Research/Data/NXForecast.csv`.
