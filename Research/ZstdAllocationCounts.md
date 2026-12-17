# Turn per-frame requests into a weighted invoice

[FrequencyBill](../RCompress/Formats/Zstd/Catalogue/Allocation/FrequencyBill.lean) extracts one numerical request for each standard frame and none from a skippable frame. Repeated or omitted numeric zeros count just like other requests at this level. A single extra request increments the corresponding weight exactly once. Distinctness prevents double charging.

[NJCountStudy](../Experiments/NJCountStudy.lean) directly sums the prices of the observed requests under two different schedules. [NJCount](Data/NJCount.csv) records per-profile comparisons. This proof justifies scoring candidates on histograms when the charge is additive and independent of neighboring frames. Reproduce with `lake exe AllocationCostStudy NJCount | cmp - Research/Data/NJCount.csv`.
