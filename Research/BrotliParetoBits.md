# Price the actual fields of a sparse key

[MapReservations](../RCompress/Formats/Shared/Search/Trade/MapReservations.lean) charges 25 bits per possible posting, using the sharp slot count. A projection over W words with projected byte length m reserves W·(36+8m) bits. It uses the full uniform projected extent. These fields are sufficient under the valid dictionary bounds. The proposed layout excludes map slack, offsets of separately allocated strings and other overhead.

For each job with T ranks and Q matching requests the model bills a scan for WTQ work, a posted table for 4T updates and WQ queries, and a projected table for TQ queries plus W construction events shared across its family. An empty population or wholly omitted core has zero indexed charges. The three axes retain their own units.

[MACellsStudy](../Experiments/MACellsStudy.lean) records the checks in [MACells](Data/MACells.csv). Reproduce with `lake exe BrotliLimitsStudy MACells | cmp - Research/Data/MACells.csv`.
