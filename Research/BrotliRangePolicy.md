# A memory-capped choice of support schedule

[SupportPolicy](../RCompress/Formats/Brotli/Snapshots/Order/SupportPolicy.lean) tests length at least 18 and enough room for two bytes per original group of eight. It performs no divisor calculation to make this choice. The threshold theorem is used in the proof. A direct scan wins ties. The cap is independent of both the packed optimization array and any per-search reward histogram.

The compact branch uses the hoisted length. The direct branch retains the original screening implementation. A caller with an existing pointer and length can supply an equivalent constant-time extent. As in the traffic theorem, list traversal behind an accessor is outside the charge. The model deliberately exposes which extra resident allocation changes the choice.

[MSPolicyStudy](../Experiments/MSPolicyStudy.lean) verifies feasibility, direct arithmetic minimization and identical final state in [MSPolicy](Data/MSPolicy.csv). Reproduce with `lake exe RangeCostsStudy MSPolicy | cmp - Research/Data/MSPolicy.csv`.
