# A sharp sparse-directory size at every admissible rank count

[DirectorySize](../RCompress/Formats/Shared/Search/DirectorySize.lean) counts one unrestricted key, at most 128 low-seven residues, at most n low-eleven residues and at most n exact values. For fields zero through n−1, distinct witnesses fill every counted position. An explicit injection supplies the lower bound on map size.

This is sharp for the proposed layout retaining all distinct posted keys. It is not a space lower bound on arbitrary search procedures. Occupied entries exclude hash slack, temporary postings, keys used by a different class and source storage. A streaming builder could fold the same four updates directly into the table.

[LWTightStudy](../Experiments/LWTightStudy.lean) records the checks in [LWTight](Data/LWTight.csv). Reproduce with `lake exe BrotliSearchStudy LWTight | cmp - Research/Data/LWTight.csv`.
