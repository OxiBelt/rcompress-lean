# A finite basis for every comparison query

[FiniteBasis](../RCompress/Formats/Zlib/Preset/FiniteBasis.lean) supplies one query per demand. For the first three use raw allowances zero, two and three. For the rest use five raw bytes and CINFO from zero through seven. The direct-header constructor supplies correct FCHECK fields, and the output limit is three. A code c grants exactly the demands at most c.

Only the ten positive demands are needed to distinguish pairs of different codes. The extra zero demand checks the empty-input convention and simplifies the finite indexing. The query relation remains the independent universal file comparison.

[NBTestStudy](../Experiments/NBTestStudy.lean) checks header readback and threshold answers. [NBTest](Data/NBTest.csv) orders the columns by code. The first character corresponds to code zero. Reproduce with `lake exe PresetTierStudy NBTest | cmp - Research/Data/NBTest.csv`.
