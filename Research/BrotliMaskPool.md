# One physical bank per requested name

[SourcePool](../RCompress/Formats/Shared/Masks/SourcePool.lean) uses the maximum-capacity array as an input to a second pass over the possible names. A positive cap builds the 28 length rows exactly once for that name. The zero case returns a shared constant with 28 empty arrays. This handles both unused names and explicitly cold bindings.

The proof identifies each cell with the independently defined row constructor. It does not assume equality of memory addresses in Lean. A physical implementation should construct an immutable bank and store a reference per binding. Copying the array contents into each binding would defeat the intended storage result. Initial compilation of raw words and transforms is a separate cost.

[MHPlanStudy](../Experiments/MHPlanStudy.lean) repeats the built-in word data under different names to isolate the effect of the index. All 450 descriptors across 25 configurations are checked in [MHPlan](Data/MHPlan.csv). Eight empty descriptors in the largest case means no mask entries at those names. Reproduce with `lake exe SharedPoolStudy MHPlan | cmp - Research/Data/MHPlan.csv`.
