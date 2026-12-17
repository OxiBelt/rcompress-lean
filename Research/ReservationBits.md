# One update changes only the selected bit

[MarkChanges](../RCompress/Algorithms/Reservation/MarkChanges.lean) divides a price k by 64. In the addressed word it ORs the existing value with the one-bit mask at k modulo 64. The proof that this mask is below 2^64 justifies the conversion to a machine word. Querying bit i after insertion is exactly its old value or equality i = k. The [word proof](ReservationWords.md) also covers out-of-order insertions.

[NPBitStudy](../Experiments/NPBitStudy.lean) checks membership against a list after every write and across the final range in [NPBit](Data/NPBit.csv). Addresses and products are natural numbers in Lean. Check native index bounds independently of the fixed-width word proof. Reproduce with `lake exe GrowthMarksStudy NPBit | cmp - Research/Data/NPBit.csv`.
