# Matching a dense forward scan

[MarkScan](../RCompress/Algorithms/Reservation/MarkScan.lean) begins with a known candidate index and price. It asks exactly the [dense feasibility question](ReservationSeek.md), using the [successor search](ReservationConsecutive.md) on failure. The initial bit meter equals the initial price. On success the meter reaches the winner's price. On exhaustion it reaches the last price actually in the table. A query one past that last bit takes no probe.

[NPScanStudy](../Experiments/NPScanStudy.lean) checks every possible starting row through the tested prefixes in [NPScan](Data/NPScan.csv). Across all runs there were 208,711 predecessor tests and 313,304 additional bit inspections. These operations have different semantics and should be kept as separate costs. Reproduce with `lake exe GrowthMarksStudy NPScan | cmp - Research/Data/NPScan.csv`.
