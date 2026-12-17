# Computing the exact agreement boundary

[FirstDifference](../RCompress/Formats/Zlib/Preset/FirstDifference.lean) reverses each retained suffix and compares until a value differs, one side ends alone or the cap is reached. If both end simultaneously, the remaining unavailable positions agree. The usual longest common suffix length on present bytes would be too short in this last case.

The comparison makes at most cap pair inspections. The list reference also traverses the input histories to find their suffixes, reverses those suffixes and uses structural recursion. For a contiguous representation, compare backward with explicit lengths and cap. If both cursors reach their beginning together, return the cap.

[NAFindStudy](../Experiments/NAFindStudy.lean) distinguishes value differences from presence differences and records first-position totals in [NAFind](Data/NAFind.csv). Reproduce with `lake exe PresetEquivalenceStudy NAFind | cmp - Research/Data/NAFind.csv`.
