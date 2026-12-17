# A score and predecessor grid

[ScoresOnly](../RCompress/Formats/Brotli/Snapshots/Order/ScoresOnly.lean) parameterizes the table by a write and read function for score and label pairs. The next decision reads predecessor scores and stores only the winning label and total. The direct format retains two natural numbers. Traceback produces the complete reverse list only at the selected root.

This layer does not assume every possible format is accurate. An information-losing representation can make later choices incorrect. The no-loss contract applies to the finite family of entries actually needed by the objective.

[MMDirectStudy](../Experiments/MMDirectStudy.lean) checks all direct links, recovers the winning order and compares it with the full witness method. The trace-step column in [MMDirect](Data/MMDirect.csv) concerns the final reconstruction, independent of the number of cells built. Reproduce with `lake exe OrderLinksStudy MMDirect | cmp - Research/Data/MMDirect.csv`.
