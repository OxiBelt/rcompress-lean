# When shared fragments are efficient

[PathFrontiers](../RCompress/Formats/Brotli/Segmentation/PathFrontiers.lean) compares all-unit execution by source fragment byte volume, temporary result bytes and modeled dependent stages. Sequential execution charges one stage per group. Private lanes add one stage to the computed prefix depth, while staging adds two and reserves n bytes. A terminal edit charges one stage after the prefix with no staged fragment payload.

The model excludes common input and output, classification work, width metadata and prefix-network temporaries. It assumes independent lanes and does not measure machine utilization. [MEProfileStudy](../Experiments/MEProfileStudy.lean) preserves the results for each pattern and length in [MEProfile](Data/MEProfile.csv), including all dominated alternatives. The first-only shortcut remains a separate choice. Reproduce with `lake exe BrotliFragmentsStudy MEProfile | cmp - Research/Data/MEProfile.csv`.
