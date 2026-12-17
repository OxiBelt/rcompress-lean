# A direct comparison with the previous guard

[RowMinimum](../RCompress/Formats/Brotli/Snapshots/Pages/RowMinimum.lean) uses the physically available unpaged alternative as a witness against the selected candidate. Its representative array and full-row label payload match the earlier tight layout exactly. The final minimum with raw storage preserves this inequality. On a failed bounded support scan both schemes keep raw storage.

The comparison applies to storage only. Indexing a page can introduce one more dependency, new field extractions and an additional resident directory. The proof charges its bytes explicitly. The model does not predict whether the extra operation pays for the improved footprint on a particular CPU.

[MLFloorStudy](../Experiments/MLFloorStudy.lean) compares each entry to both the older cache and its independently computed scalar pair. The cap dependence is retained in [MLFloor](Data/MLFloor.csv), including the no-cache and partial-overflow regimes. Reproduce with `lake exe LabelMenuStudy MLFloor | cmp - Research/Data/MLFloor.csv`.
