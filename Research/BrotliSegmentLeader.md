# Run the fragment operation only at marked starts

[RewriteCells](../RCompress/Formats/Brotli/Segmentation/RewriteCells.lean) asks for one result per possible start. It tests the start mark before the fragment read, so an unmarked position performs no rewrite. The leading cell obtains the same bounded input slice as the scalar walk. Crossing the first fragment clears the first-only control.

This design removes repeated evaluation of a multi-byte unit. It introduces a variable-length result at a subset of locations, with a separate output placement problem.

[MECellStudy](../Experiments/MECellStudy.lean) records the checks in [MECell](Data/MECell.csv). Reproduce with `lake exe BrotliFragmentsStudy MECell | cmp - Research/Data/MECell.csv`.
