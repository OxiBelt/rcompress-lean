# Recover the exact shape of delivered output

[BorrowedCases](../RCompress/Algorithms/Seeds/BorrowedCases.lean) proves the shape equation by induction over the original cuts. Each accepted group consumes its declared length. The new base satisfies the same growing invariant and is a valid argument for the next group. A per-group upper bound on the bills then bounds every delivered buffer. This conclusion requires success. A bill is a length summary and does not itself establish valid distances.

[NEMeasureStudy](../Experiments/NEMeasureStudy.lean) varies initial lengths, window sizes, number of equal-sized packets and payload lengths up to 128. [NEMeasure](Data/NEMeasure.csv) includes the final case with 511 old bytes, 3,968 emitted bytes and 4,479 occupied slots out of 32,768. Keep ownership of collected output outside the rolling history allocation model. Reproduce with `lake exe SeedReplayStudy NEMeasure | cmp - Research/Data/NEMeasure.csv`.
