# Compiled rewards from page masks

[ActiveRewards](../RCompress/Formats/Brotli/Snapshots/Order/ActiveRewards.lean) computes one set mask per page. It stores a separate record of the alphabet size so an inactive subset can bypass the whole list. Active subsets count how many masks are contained. Earlier proofs turn the individual zero-or-one prices into this count. No assumption of a uniform symbol distribution is needed.

The direct evaluator can still be expensive with many pages. At sixteen symbols and 31 pages, 14,826 cells need the full list. Repeated masks suggest grouping by multiplicity or using a subset sum transform. Charge the membership checks separately from grid construction and from reading the resulting table.

[MNMasksStudy](../Experiments/MNMasksStudy.lean) exercises every subset through sixteen labels and checks the unoptimized score on all smaller states and every 211th larger one. The two forms agree in the checked cases in [MNMasks](Data/MNMasks.csv) and universally by the proof. Reproduce with `lake exe OrderPagesStudy MNMasks | cmp - Research/Data/MNMasks.csv`.
