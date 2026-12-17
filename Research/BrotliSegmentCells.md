# Partition active output fragments and quiet followers

[CellPartition](../RCompress/Formats/Brotli/Segmentation/CellPartition.lean) maps the candidate positions over the input extent. Separating the first range and shifting the later indices establishes the per-piece partition. Keeping all empty slots preserves the original positions and permits direct indexing by the owner.

Compacting slot metadata is a separate transformation. Removing those entries without translating indices would break the indexed readback proof.

[MESplitStudy](../Experiments/MESplitStudy.lean) records the checks in [MESplit](Data/MESplit.csv). Reproduce with `lake exe BrotliFragmentsStudy MESplit | cmp - Research/Data/MESplit.csv`.
