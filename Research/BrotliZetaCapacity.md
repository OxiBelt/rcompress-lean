# Sharp counter capacity for a complete reward grid

[SmallCounter](../RCompress/Formats/Brotli/Snapshots/Order/SmallCounter.lean) bounds every stage by the page count. The encoded results are exact under the corresponding power-of-two cutoff. Conversely, every admitted page is covered at the full mask, so its result equals the entire page count. No single decoded value of the stated width can reach the first excluded count. This argument even covers a missing full-mask slot with the default zero result.

A support limit bounds the number of slots and does not bound their values. Check both before allocating. The necessity result concerns a complete single-counter table. An implementation storing only active queries or splitting counts into several components has different requirements. In particular, the full mask need not earn any prefix reward.

[MOFiniteStudy](../Experiments/MOFiniteStudy.lean) deliberately runs raw narrow counters outside their valid envelope and compares every cell to a natural table. [MOFinite](Data/MOFinite.csv) retains those failures. Use guarded selection when correctness is required. Reproduce with `lake exe ZetaSetupStudy MOFinite | cmp - Research/Data/MOFinite.csv`.
