# Prune before crossing two independent choices

[ChoiceCover](../RCompress/Formats/Shared/Search/Trade/ChoiceCover.lean) joins the two assignment lists and adds their cost vectors. Choosing the covering witness on each side yields a joined cost no larger on any axis. The proof imposes no assumption of a total cost order.

The savings in [MACover](Data/MACover.csv) from [MACoverStudy](../Experiments/MACoverStudy.lean) are candidate-pair counts, excluding filtering overhead. They depend on the input distribution. An already incomparable input can receive no reduction at all. Reproduce with `lake exe BrotliChoicesStudy MACover | cmp - Research/Data/MACover.csv`.
