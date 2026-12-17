# All dictionary rows under two simultaneous bounds

[ReadbackArrays](../RCompress/Formats/Brotli/Segmentation/ReadbackArrays.lean) indexes each base length from 4 through 31 at position length minus four. A row retains the first min(cap,population) base entries. Requests outside these lengths fall back to the uncached dictionary operation so even auxiliary calls have the original meaning.

For a valid word list charge four source bytes to each retained entry. The defining offset recurrence adds n bytes per word at length n, so every row can pay its charge. The offset stabilizes beyond the depth vector. Hence the retained mask payload is at most twice the original byte count and at most 224 times the cap, in bytes. The calculation excludes 28 row descriptors, the dictionary itself, allocation overhead and temporary setup storage.

[MGCopyStudy](../Experiments/MGCopyStudy.lean) checks every index around both ends of the modeled interval, including a synthetic word list populated at lengths 0 through 32. The 44 page configurations in [MGCopy](Data/MGCopy.csv) include the zero cap and saturation. For example a built-in cap of 8 reserves 168 masks or 1,344 bytes. Reproduce with `lake exe BrotliSnapshotsStudy MGCopy | cmp - Research/Data/MGCopy.csv`.
