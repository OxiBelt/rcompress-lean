# One reader for unpaged and paged labels

[ChosenLayout](../RCompress/Formats/Brotli/Snapshots/Pages/ChosenLayout.lean) interprets period zero as a dense label vector with explicit count, and each positive period as the byte-addressed directory and page payload. In both modes the last lookup reads an integer from the same packed representative array. The count stops zero-width label rows accepting an absent position.

A candidate with an invalid directory can fail construction. The admission theorem establishes a sufficient size condition for the intended domain, and the readback theorem is conditional only on successful construction and support validity. Replacing the physical layout cannot change the logical entry.

[MLSelectStudy](../Experiments/MLSelectStudy.lean) constructs three orders and eight periods including zero for every synthetic source. It checks both the cost function and all lookups up to the first miss in [MLSelect](Data/MLSelect.csv). Reproduce with `lake exe LabelMenuStudy MLSelect | cmp - Research/Data/MLSelect.csv`.
