# Excluding inactive transform groups

[ActiveBindings](../RCompress/Formats/Shared/Masks/ActiveBindings.lean) scans the transform array for a whole-word action. Identity, omissions and first-only edits do not consult the cached mask. Replace an ineligible binding's request with zero before aggregation. Active demands still have witnesses at the same positions. Monotonicity gives a non-increase in total initialized entries.

This optimization preserves active requests under the original policy. Arbitrary raw input still passes through the dictionary validator. An eligible binding can use few or none of its requested entries on a given trace. Further reductions would require workload evidence or a different coverage guarantee.

[MHOpStudy](../Experiments/MHOpStudy.lean) assigns larger requests to inactive groups than to active ones, then adds whole-word transformations in stages. It probes all pages and records prefilter and postfilter counts in [MHOp](Data/MHOp.csv). The saving comes from eliminating excess setup at a shared name, even when that name stays active. Reproduce with `lake exe SharedReuseStudy MHOp | cmp - Research/Data/MHOp.csv`.
