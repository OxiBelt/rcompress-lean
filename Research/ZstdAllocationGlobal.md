# Optimal complete wire length under private assignment

[ReceiverMinimum](../RCompress/Formats/Zstd/Catalogue/Allocation/ReceiverMinimum.lean) combines the frequency theorem with the cross-route byte identity for a fixed input and fixed block bodies. The candidate proof explicitly constructs the receiver that can decode the chosen assignment. The byte ordering is over emitted Zstandard files. Additional dictionary distribution, repeated source loading and different block choices are outside that objective.

[NJGlobalStudy](../Experiments/NJGlobalStudy.lean) exercises underprovisioned, exact and surplus pools with four request vectors in [NJGlobal](Data/NJGlobal.csv). No output is selected when the filtered pool is too small. A native caller should also account for the cost of negotiating new files and any already shared default. Reproduce with `lake exe AllocationFileStudy NJGlobal | cmp - Research/Data/NJGlobal.csv`.
