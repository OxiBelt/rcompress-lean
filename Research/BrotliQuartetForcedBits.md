# Reconstructing the forced prefix

[HeaderLookup](../RCompress/Formats/Brotli/Segmentation/HeaderLookup.lean) removes q leading zeroes and the following one from the row for arrival q. The first three arrivals retain three, two and one trailing bits respectively. Shift arrival three contributes no variable bits. The two groups of six variable bits fit in one UInt16.

To reconstruct, insert a one at each selected row's known start and place its saved suffix above that position. The complete Shift row for arrival three is the constant eight. Reconstruction is proved on the reachable pattern set. A random 28-bit mask can violate the forced prefix, so this packing is unsuitable for general bit matrices.

[MFBuildStudy](../Experiments/MFBuildStudy.lean) checks round trips and integer conversion on the entire table in [MFBuild](Data/MFBuild.csv). Sixty patterns admit smaller ranks, but the twelve-bit representation allows direct expansion with shifts and masks after one load. Reproduce with `lake exe BrotliTilesStudy MFBuild | cmp - Research/Data/MFBuild.csv`.
